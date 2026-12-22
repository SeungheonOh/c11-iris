module

public import Tests.Fixtures
public import Std.Data.HashSet

@[expose] public section

/-!
# `c11-check` CLI Driver

Checks and explores normalized schema-2 C translation units (`RawTU` JSON) or
built-in fixtures using total checked lowering (`C11.Frontend.lower`) and
deduplicated bounded breadth-first exploration over `C11.stepsTagged`.

Outcomes:
- `OK`: all explored executions terminate with values and no faults.
- `FAULT <reason>`: a reachable undefined-behavior / fault state was found.
- `OUT_OF_FUEL`: the state or depth bound was reached before exhausting paths.
-/

open C11 C11.Frontend

def usage : String :=
  "Usage:\n" ++
  "  c11-check [options] <file.raw.json>\n" ++
  "  c11-check --fixture <name> [options]\n\n" ++
  "Options:\n" ++
  "  --help                Show this help message\n" ++
  "  --fixture <name>      Use built-in fixture: sum_array, pair_alloc, unseq_race, strict_alias_bad, goto_cleanup\n" ++
  "  --dump-json           Print normalized schema-2 JSON for the selected RawTU\n" ++
  "  --no-strict-aliasing  Disable effective-type checks during execution\n" ++
  "  --no-nondet-malloc    Only explore the successful malloc branch\n" ++
  "  --bfs <maxStates>     Bounded BFS state cap (default 4000)\n" ++
  "  --fuel <maxSteps>     Bounded BFS depth cap (default 400)\n" ++
  "  --entry <fn>          Entry function name (default: 'main' if present, else first function in TU)\n"

inductive BfsOutcome where
  | allOk (values : List Val) (explored : Nat)
  | fault (reason : FaultReason) (depth : Nat) (explored : Nat)
  | outOfFuel (explored : Nat) (pending : Nat) (values : List Val)
  deriving Inhabited

/-- Canonical structural key over `(ExecExpr, MemState)` for BFS visited-state deduplication. -/
def memStateKey (m : MemState) : String :=
  let heapEntries := m.heap.toList.map (fun (loc, mb) => s!"{repr loc}={repr mb}")
  let infoEntries := m.info.toList.map (fun (aid, am) => s!"{repr aid}={repr am}")
  let lifeEntries := m.life.toList.map (fun (aid, l) => s!"{repr aid}={repr l}")
  let effEntries := m.effective.toList.map (fun (aid, e) => s!"{repr aid}={repr e}")
  s!"s={m.nextStack};h={m.nextHeap};H={heapEntries};I={infoEntries};L={lifeEntries};E={effEntries}"

def stateKey (e : ExecExpr) (σ : State) : String :=
  s!"{repr e}||{memStateKey σ.mem}"

/-- Bounded BFS over all-choice `C11.stepsTagged` with visited-state deduplication
    and an amortized O(1) two-list FIFO queue. Checks `.fault` before checking the
    state-cap bound so already-dequeued faults are always reported. -/
partial def bfsExplore (maxStates maxDepth : Nat) (start : ExecExpr) (σ₀ : State) :
    BfsOutcome :=
  let rec loop (front back : List (ExecExpr × State × Nat))
      (visited : Std.HashSet String)
      (explored : Nat) (values : List Val) (hitFuel : Bool) : BfsOutcome :=
    match front with
    | [] =>
      match back with
      | [] =>
        if hitFuel then .outOfFuel explored 0 values
        else .allOk values explored
      | _ => loop back.reverse [] visited explored values hitFuel
    | (e, σ, d) :: rest =>
      match e with
      | .fault r =>
        .fault r d (explored + 1)
      | .val v =>
        let values' := if values.any (fun x => reprStr x == reprStr v) then values else v :: values
        if explored ≥ maxStates then
          .outOfFuel explored (rest.length + back.length + 1) values'
        else
          loop rest back visited (explored + 1) values' hitFuel
      | _ =>
        if explored ≥ maxStates then
          .outOfFuel explored (rest.length + back.length + 1) values
        else if d ≥ maxDepth then
          loop rest back visited (explored + 1) values true
        else
          let succs := stepsTagged e σ
          match succs with
          | [] => .fault .malformedCore d (explored + 1)
          | _ =>
            let (back', visited') :=
              succs.foldl (fun (b, vis) (_, e', σ') =>
                let k := stateKey e' σ'
                if vis.contains k then (b, vis)
                else ((e', σ', d + 1) :: b, vis.insert k))
                (back, visited)
            loop rest back' visited' (explored + 1) values hitFuel
  let k0 := stateKey start σ₀
  loop [(start, σ₀, 0)] [] (Std.HashSet.emptyWithCapacity.insert k0) 0 [] false

def runTU (tu : RawTU) (entryOverride? : Option String)
    (strictA nondetMalloc dumpJson : Bool) (maxStates maxDepth : Nat) : IO UInt32 := do
  if dumpJson then
    IO.println (Lean.Json.pretty (Lean.toJson tu))
    return 0
  match lower tu with
  | .error diag =>
    IO.eprintln s!"Lowering error: {diag}"
    return 1
  | .ok prog =>
    IO.println s!"Lowered: {prog.tagEnv.length} tags, {prog.globals.length} globals, {prog.funs.length} functions (ProgramWF)."
    if prog.funs.isEmpty then
      IO.eprintln "Error: translation unit contains no function definitions."
      return 1
    let defaultEntry? :=
      if prog.funs.any (fun f => f.name == "main") then some "main"
      else prog.funs.head?.map (·.name)
    let entryName? := entryOverride?.orElse (fun _ => defaultEntry?)
    match entryName? with
    | none =>
      IO.eprintln "Error: no entry function available."
      return 1
    | some fn =>
      let cfg : Config := { strictAliasing := strictA, nondetMalloc }
      match initState prog cfg with
      | .error r =>
        IO.eprintln s!"initState fault: {repr r}"
        return 2
      | .ok σ₀ =>
        let start : ExecExpr :=
          .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr fn)) []
        match bfsExplore maxStates maxDepth start σ₀ with
        | .allOk vals explored =>
          IO.println s!"[{fn}] OK (explored {explored} states; terminal values: {repr vals.reverse})"
          return 0
        | .fault r depth explored =>
          IO.println s!"[{fn}] FAULT {repr r} at depth {depth} (explored {explored} states)"
          return 2
        | .outOfFuel explored pending vals =>
          IO.println s!"[{fn}] OUT_OF_FUEL (explored {explored} states, {pending} pending; values seen: {repr vals.reverse})"
          return 3

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let mut strictA := true
  let mut nondetMalloc := true
  let mut dumpJson := false
  let mut maxStates : Nat := 4000
  let mut maxDepth : Nat := 400
  let mut fixture? : Option String := none
  let mut entryOverride? : Option String := none
  let mut file? : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--fixture" :: nm :: r =>
      if fixture?.isSome then
        IO.eprintln s!"Error: --fixture specified more than once.\n{usage}"
        return 1
      fixture? := some nm; rest := r
    | "--dump-json" :: r => dumpJson := true; rest := r
    | "--no-strict-aliasing" :: r => strictA := false; rest := r
    | "--no-nondet-malloc" :: r => nondetMalloc := false; rest := r
    | "--entry" :: fn :: r => entryOverride? := some fn; rest := r
    | "--bfs" :: n :: r =>
      match n.toNat? with
      | some k => maxStates := k; rest := r
      | none => IO.eprintln s!"Invalid --bfs count: {n}"; return 1
    | "--fuel" :: n :: r =>
      match n.toNat? with
      | some k => maxDepth := k; rest := r
      | none => IO.eprintln s!"Invalid --fuel count: {n}"; return 1
    | f :: r =>
      if f.startsWith "-" then
        IO.eprintln s!"Unknown flag: {f}\n{usage}"
        return 1
      if file?.isSome then
        IO.eprintln s!"Error: multiple input files specified ({f}).\n{usage}"
        return 1
      file? := some f
      rest := r
    | [] => break

  if fixture?.isSome && file?.isSome then
    IO.eprintln s!"Error: cannot specify both --fixture and an input file.\n{usage}"
    return 1

  match fixture? with
  | some nm =>
    match Tests.Fixtures.lookupFixture? nm with
    | none =>
      IO.eprintln s!"Unknown fixture '{nm}'. Available: {Tests.Fixtures.allFixtureNames}"
      return 1
    | some (tu, defaultEntry) =>
      runTU tu (entryOverride?.orElse (fun _ => some defaultEntry)) strictA nondetMalloc dumpJson maxStates maxDepth
  | none =>
    let some path := file?
      | IO.eprintln s!"No input JSON file provided.\n{usage}"; return 1
    let txt ← IO.FS.readFile path
    match Lean.Json.parse txt >>= Lean.fromJson? (α := RawTU) with
    | .error err =>
      IO.eprintln s!"JSON parse error: {err}"
      return 1
    | .ok tu =>
      runTU tu entryOverride? strictA nondetMalloc dumpJson maxStates maxDepth
