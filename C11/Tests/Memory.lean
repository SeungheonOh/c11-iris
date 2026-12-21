module

public import C11.Memory

@[expose] public section

/-!
# Memory Model Verification Suite (`C11.Memory`)

Kernel-verified checks covering core memory invariants:
1. Subobject bounds: `&s.x + 1` succeeds (one-past); `*(&s.x + 1)` returns `.error .outOfBounds`.
2. 2D matrix bounds (`int a[4][5]`): `a[2][2]` stores/loads `42`; `a[1][7]` returns `.error .outOfBounds`.
3. Pointer subtraction & ordering: `&s.y - &s.x` faults; `&s.x < &s.y` returns `1`; `&a[4] - &a[1]` returns `3`.
4. Lifecycle: `free(NULL)` succeeds; `free(p); p == p` and double `free(p)` fault with `.deadAllocation`.
5. Alignment cast: `(int *)((unsigned char *)&x + 1)` faults with `.misaligned`.
6. Strict aliasing (`strict = true`): `*(int *)&long_g` faults with `.effectiveType`;
   padded `struct Pair` (LP64 16 bytes) whole-struct heap store establishes `.established`
   and permits repeated `p->x` stores and `p->y` reads.
7. Representation copy: `memcpyBytes` preserves `MemByte.ptrFrag` provenance; raw bytes cannot
   forge non-null pointers; overlapping `memcpyBytes` faults while `memmoveBytes` succeeds.
8. `MemWF` preservation across `empty → mallocHeap → storeObj → memcpyBytes → freeHeap`.
-/

namespace C11.Tests

open C11 (TagEnv CType IntType Qualifiers StorageDuration AllocId computeStructLayout
  sizeof alignof sizeofInt inRange tInt tUChar tLong tPtrdiff)
open C11
-- =========================================================================
-- Symbolic Codec & Heap Reading Lemmas
-- =========================================================================

theorem encodeObj_int (te : TagEnv) (τi : IntType) (n : Int) (hin : inRange τi n = true) :
    encodeObj te (.int τi) (.specified (.int τi n)) = some (encodeInt τi n) := by
  simp [encodeObj, typeDepth, typeDepthAux, encodeObjAux, hin]

theorem decodeObj_int (te : TagEnv) (τi : IntType) (bs : List MemByte) :
    decodeObj te (.int τi) bs = decodeInt τi bs := by
  simp [decodeObj, typeDepth, typeDepthAux, decodeObjAux]

theorem encodeObj_ptr (te : TagEnv) (q : Qualifiers) (pt : CType) (p : PtrVal) :
    encodeObj te (.ptr q pt) (.specified (.ptr p)) = some (encodePtr p) := by
  simp [encodeObj, typeDepth, typeDepthAux, encodeObjAux]

theorem decodeObj_ptr (te : TagEnv) (q : Qualifiers) (pt : CType) (bs : List MemByte) :
    decodeObj te (.ptr q pt) bs = decodePtrTyped (.ptr q pt) bs := by
  simp [decodeObj, typeDepth, typeDepthAux, decodeObjAux]

theorem readBytesFromHeap_eq {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {bs : List MemByte}
    (hall : ∀ i (hi : i < bs.length), h.get? ⟨aid, start + i⟩ = some (some bs[i])) :
    readBytesFromHeap h aid start bs.length = some bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, readBytesFromHeap]
    have h0 : h.get? ⟨aid, start⟩ = some (some b) := by
      have := hall 0 (by simp)
      simpa using this
    rw [h0]
    have hrest : readBytesFromHeap h aid (start + 1) rest.length = some rest := by
      apply ih
      intro i hi
      have := hall (i + 1) (by simp; omega)
      have heq : start + (i + 1) = (start + 1) + i := by omega
      rw [heq] at this
      simpa using this
    rw [hrest]; rfl

theorem readBytesFromHeap_writeBytesToHeap {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {start : Nat} {bs : List MemByte} :
    readBytesFromHeap (writeBytesToHeap h aid start bs) aid start bs.length = some bs := by
  apply readBytesFromHeap_eq
  intro i hi
  rw [get?_writeBytesToHeap]
  have hcond : (⟨aid, start + i⟩ : ByteLoc).aid = aid ∧
      start ≤ (⟨aid, start + i⟩ : ByteLoc).off ∧
      (⟨aid, start + i⟩ : ByteLoc).off < start + bs.length :=
    ⟨rfl, Nat.le_add_right _ _, by dsimp; omega⟩
  rw [ite_eq_left hcond]
  have hsub : start + i - start = i := by omega
  simp [hsub, hi]

-- =========================================================================
-- Shared LP64 Tag Environments
-- =========================================================================

def tagS : TagEnv :=
  [("S", computeStructLayout [] [("x", .int tInt), ("y", .int tInt)])]

/-- Padded LP64 struct fixture (`{ char a; int b; }`, size 8, align 4).
    `tag` @[0,1), pad [1,4), `x` @[4,8), `y` @[8,12), `flag` @[12,13), pad [13,16). -/
def tagPair : TagEnv :=
  [("Pair", computeStructLayout []
    [("tag", .int tUChar), ("x", .int tInt), ("y", .int tInt), ("flag", .int tUChar)])]

theorem pair_layout_lp64 :
    sizeof tagPair (.struct "Pair") = 16 ∧
    alignof tagPair (.struct "Pair") = 4 := by
  decide

-- =========================================================================
-- 1. Subobject Bounds: `&s.x + 1` OK, `*(&s.x + 1)` Fault(.outOfBounds)
-- =========================================================================

theorem subobject_one_past_and_oob :
    (do
      let (_, p, m1) ← createStack tagS MemState.empty (.struct "S")
      let px ← memberShift tagS m1 p "S" "x"
      let px1 ← arrayShift tagS m1 px 1
      match loadObj tagS true m1 px1 (.int tInt) with
      | .error .outOfBounds => .ok true
      | _ => .error .malformedCore) = Except.ok true := by
  rfl

-- =========================================================================
-- 2. 2D Matrix Bounds: `a[2][2] = 42` OK, `a[1][7]` Fault(.outOfBounds)
-- =========================================================================

def matTy : CType := .array (.array (.int tInt) (some 5)) (some 4)

theorem matrix_inbounds_and_oob :
    (do
      let (_, p, m1) ← createStack [] MemState.empty matTy
      let pOuter ← arrayDecay [] m1 p
      let pRow2 ← arrayShift [] m1 pOuter 2
      let pRow2Arr ← arrayDecay [] m1 pRow2
      let p22 ← arrayShift [] m1 pRow2Arr 2
      let m2 ← storeObj [] true m1 p22 (.int tInt) (.specified (.int tInt 42))
      let v ← loadObj [] true m2 p22 (.int tInt)
      let pRow1 ← arrayShift [] m2 pOuter 1
      let pRow1Arr ← arrayDecay [] m2 pRow1
      match arrayShift [] m2 pRow1Arr 7 with
      | .error .outOfBounds => .ok v
      | _ => .error .malformedCore) = Except.ok (.specified (.int tInt 42)) := by
  have hrange42 : inRange tInt 42 = true := by
    simp [inRange, intMin, intMax, intWidthBits, tInt]
  have henc : encodeObj [] (.int tInt) (.specified (.int tInt 42)) = some (encodeInt tInt 42) :=
    encodeObj_int [] tInt 42 hrange42
  have hlen : (encodeInt tInt 42).length = 4 := encodeInt_length tInt 42
  have hread : ∀ h0,
      readBytesFromHeap (writeBytesToHeap h0 (.stack 1) 48 (encodeInt tInt 42))
        (.stack 1) 48 4 = some (encodeInt tInt 42) := fun h0 => by
    simpa [hlen] using
      (readBytesFromHeap_writeBytesToHeap (h := h0) (aid := .stack 1) (start := 48)
        (bs := encodeInt tInt 42))
  have hdec : decodeObj [] (.int tInt) (encodeInt tInt 42) = some (.specified (.int tInt 42)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tInt 42 hrange42
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 80 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) ⟨.automatic, .declared matTy, 80, 4, false⟩
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared matTy)
    nextStack := 2, nextHeap := 1 }
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.stack 1) 48 (encodeInt tInt 42)
    effective := m1.effective.insert (.stack 1) (.declared matTy) }
  have h1 : createStack [] MemState.empty matTy =
      .ok (.stack 1, initialDeclaredPtr (.stack 1) matTy, m1) := by
    simp [createStack, matTy, sizeof, sizeofInt, alignof, alignofInt, tInt, MemState.empty, m1]
  have h2 : arrayDecay [] m1 (initialDeclaredPtr (.stack 1) matTy) =
      .ok (.obj (.stack 1) (.array matTy []) 0) := by
    simp [arrayDecay, requireLive, m1, ext_get?_insert_self, initialDeclaredPtr,
      resolveDomain, resolvePath, resolvePath.go, SubobjDomain.elemPath,
      matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h3 : arrayShift [] m1 (.obj (.stack 1) (.array matTy []) 0) 2 =
      .ok (.obj (.stack 1) (.array matTy []) 2) := by
    simp [arrayShift, requireLive, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h4 : arrayDecay [] m1 (.obj (.stack 1) (.array matTy []) 2) =
      .ok (.obj (.stack 1) (.array matTy [.index 2]) 0) := by
    simp [arrayDecay, requireLive, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      SubobjDomain.elemPath, matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h5 : arrayShift [] m1 (.obj (.stack 1) (.array matTy [.index 2]) 0) 2 =
      .ok (.obj (.stack 1) (.array matTy [.index 2]) 2) := by
    simp [arrayShift, requireLive, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h6 : storeObj [] true m1 (.obj (.stack 1) (.array matTy [.index 2]) 2) (.int tInt)
      (.specified (.int tInt 42)) = .ok m2 := by
    simp only [storeObj, henc, hlen]
    simp [requireLive, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      pathIsConst, pathIsConst.go, checkEffectiveWrite, resolveEffSubobj, accessPathOf, effCompatible, matTy, sizeof, sizeofInt,
      alignof, alignofInt, tInt, m2, bind, Except.bind, pure, Except.pure]
  have h7 : loadObj [] true m2 (.obj (.stack 1) (.array matTy [.index 2]) 2) (.int tInt) =
      .ok (.specified (.int tInt 42)) := by
    have hreq : requireLive m2 (.stack 1) = .ok ⟨.automatic, .declared matTy, 80, 4, false⟩ := by
      simp [requireLive, m2, m1]
    have hdom : resolveDomain [] (.array matTy [.index 2]) =
        some ⟨40, .int tInt, 4, 5⟩ := rfl
    have hce : checkEffectiveRead [] true m2 (.stack 1) [.index 2, .index 2] 48 (.int tInt) = .ok () := by
      simp [checkEffectiveRead, resolveEffSubobj, m2, m1, isCharacterType, resolvePath, resolvePath.go,
        effCompatible, matTy, sizeof, sizeofInt, tInt]
    have hreadM2 : readBytesFromHeap m2.heap (.stack 1) 48 4 = some (encodeInt tInt 42) := hread m1.heap
    unfold loadObj
    simp only [hreq, hdom, bind, Except.bind, pure, Except.pure,
      show sizeof [] (.int tInt) = 4 from rfl, show alignof [] (.int tInt) = 4 from rfl,
      show (2 : Nat) ≥ 5 ↔ False from by simp, show (48 : Nat) + 4 > 80 ↔ False from by simp,
      show (4 == 0) = false from rfl, show (48 % max 1 4 != 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, accessPathOf, List.cons_append, List.nil_append,
      hce, hreadM2, hdec]
  have h8 : arrayShift [] m2 (.obj (.stack 1) (.array matTy []) 0) 1 =
      .ok (.obj (.stack 1) (.array matTy []) 1) := by
    simp [arrayShift, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h9 : arrayDecay [] m2 (.obj (.stack 1) (.array matTy []) 1) =
      .ok (.obj (.stack 1) (.array matTy [.index 1]) 0) := by
    simp [arrayDecay, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      SubobjDomain.elemPath, matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  have h10 : arrayShift [] m2 (.obj (.stack 1) (.array matTy [.index 1]) 0) 7 =
      .error .outOfBounds := by
    simp [arrayShift, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      matTy, sizeof, sizeofInt, tInt, bind, Except.bind, pure, Except.pure]
  rw [h1]; dsimp only [bind, Except.bind]
  rw [h2]; dsimp only [bind, Except.bind]
  rw [h3]; dsimp only [bind, Except.bind]
  rw [h4]; dsimp only [bind, Except.bind]
  rw [h5]; dsimp only [bind, Except.bind]
  rw [h6]; dsimp only [bind, Except.bind]
  rw [h7]; dsimp only [bind, Except.bind]
  rw [h8]; dsimp only [bind, Except.bind]
  rw [h9]; dsimp only [bind, Except.bind]
  rw [h10]

-- =========================================================================
-- 3. Pointer Subtraction & Ordering
-- =========================================================================

theorem ptr_diff_distinct_members_faults :
    (do
      let (_, p, m1) ← createStack tagS MemState.empty (.struct "S")
      let px ← memberShift tagS m1 p "S" "x"
      let py ← memberShift tagS m1 p "S" "y"
      ptrDiff tagS m1 py px) = Except.error .invalidPointer := by
  rfl

theorem ptr_cmp_struct_siblings_ok :
    (do
      let (_, p, m1) ← createStack tagS MemState.empty (.struct "S")
      let px ← memberShift tagS m1 p "S" "x"
      let py ← memberShift tagS m1 p "S" "y"
      ptrCmp tagS m1 .lt px py) = Except.ok 1 := by
  rfl

theorem ptr_diff_same_array_ok :
    (do
      let (_, p, m1) ← createStack [] MemState.empty (.array (.int tInt) (some 5))
      let pArr ← arrayDecay [] m1 p
      let p1 ← arrayShift [] m1 pArr 1
      let p4 ← arrayShift [] m1 pArr 4
      ptrDiff [] m1 p4 p1) = Except.ok 3 := by
  rfl

-- =========================================================================
-- 4. Allocation Lifecycle: free(NULL), free(p); p==p, double free
-- =========================================================================

theorem free_null_noop :
    freeHeap [] MemState.empty .null = Except.ok MemState.empty := by
  rfl

theorem use_after_free_eq_cmp_faults :
    (do
      let (_, p, m1) ← mallocHeap [] MemState.empty (some (.int tInt)) 4 4
      let m2 ← freeHeap [] m1 p
      ptrCmp [] m2 .eq p p) = Except.error .deadAllocation := by
  rfl

theorem double_free_faults :
    (do
      let (_, p, m1) ← mallocHeap [] MemState.empty (some (.int tInt)) 4 4
      let m2 ← freeHeap [] m1 p
      freeHeap [] m2 p) = Except.error .deadAllocation := by
  rfl

-- =========================================================================
-- 5. Misaligned Pointer Conversion Faults
-- =========================================================================

theorem misaligned_ptr_conv_faults :
    (do
      let (_, p, m1) ← createStack [] MemState.empty (.int tInt)
      let pb ← convPtr [] m1 (.int tUChar) p
      let pb1 ← arrayShift [] m1 pb 1
      convPtr [] m1 (.int tInt) pb1) = Except.error .misaligned := by
  rfl

-- =========================================================================
-- 6. Strict Aliasing: `*(int *)&long_g` Fault; Padded `struct Pair` Store → Field Access
-- =========================================================================

theorem strict_aliasing_long_as_int_faults :
    (do
      let m1 ← allocDeclared [] MemState.empty (.global "g") .static (.int tLong)
        (encodeInt tLong 77) false
      let pg := initialDeclaredPtr (.global "g") (.int tLong)
      loadObj [] true m1 pg (.int tInt)) = Except.error .effectiveType := by
  rfl

def pairInitVal : LoadedVal :=
  .specified (.struct
    [.specified (.int tUChar 1),
     .specified (.int tInt 0),
     .specified (.int tInt 25),
     .specified (.int tUChar 0)])

theorem strict_aliasing_padded_pair_workflow :
    (do
      let (aid, p, m1) ← mallocHeap tagPair MemState.empty (some (.struct "Pair")) 16 8
      let m2 ← storeObj tagPair true m1 p (.struct "Pair") pairInitVal
      let px ← memberShift tagPair m2 p "Pair" "x"
      let py ← memberShift tagPair m2 p "Pair" "y"
      let m3 ← storeObj tagPair true m2 px (.int tInt) (.specified (.int tInt 1))
      let m4 ← storeObj tagPair true m3 px (.int tInt) (.specified (.int tInt 17))
      let vx ← loadObj tagPair true m4 px (.int tInt)
      let vy ← loadObj tagPair true m4 py (.int tInt)
      let m5 ← freeHeap tagPair m4 p
      match m2.effective.get? aid, m5.life.get? aid with
      | some (.established (.struct "Pair")), some .dead => .ok (vx, vy)
      | _, _ => .error .malformedCore) =
      Except.ok (.specified (.int tInt 17), .specified (.int tInt 25)) := by
  let pairBytes : List MemByte :=
    encodeInt tUChar 1 ++ List.replicate 3 .unspec ++
    encodeInt tInt 0 ++ encodeInt tInt 25 ++
    encodeInt tUChar 0 ++ List.replicate 3 .unspec
  have hltP : lookupTag tagPair "Pair" =
      some (.structDef
        [{ name := "tag", ty := .int tUChar, offset := 0 },
         { name := "x", ty := .int tInt, offset := 4 },
         { name := "y", ty := .int tInt, offset := 8 },
         { name := "flag", ty := .int tUChar, offset := 12 }] none 16 4) := rfl
  have hszP : sizeof tagPair (.struct "Pair") = 16 := rfl
  have halP : alignof tagPair (.struct "Pair") = 4 := rfl
  have hszI : sizeof tagPair (.int tInt) = 4 := rfl
  have halI : alignof tagPair (.int tInt) = 4 := rfl
  have hEncPair : encodeObj tagPair (.struct "Pair") pairInitVal = some pairBytes := by
    have h1 : encodeObjAux 1 tagPair (.int tUChar) (.specified (.int tUChar 1)) = some (encodeInt tUChar 1) := by
      simp [encodeObjAux, tUChar, inRange, intMin, intMax, intWidthBits]
    have h2 : encodeObjAux 1 tagPair (.int tInt) (.specified (.int tInt 0)) = some (encodeInt tInt 0) := by
      simp [encodeObjAux, tInt, inRange, intMin, intMax, intWidthBits]
    have h3 : encodeObjAux 1 tagPair (.int tInt) (.specified (.int tInt 25)) = some (encodeInt tInt 25) := by
      simp [encodeObjAux, tInt, inRange, intMin, intMax, intWidthBits]
    have h4 : encodeObjAux 1 tagPair (.int tUChar) (.specified (.int tUChar 0)) = some (encodeInt tUChar 0) := by
      simp [encodeObjAux, tUChar, inRange, intMin, intMax, intWidthBits]
    have hd : typeDepth tagPair (.struct "Pair") = 2 := by
      unfold typeDepth
      have hlenT : tagPair.length + 1 = 2 := rfl
      rw [hlenT]
      unfold typeDepthAux
      rw [hltP]
      simp [List.foldl, typeDepthAux]
    rw [encodeObj, hd]
    unfold encodeObjAux
    simp only [pairInitVal, hltP, encodeStructFieldsAux, h1, h2, h3, h4, encodeInt_length,
      sizeofInt, tInt, tUChar, bind, Option.bind, pure, pairBytes, List.append_assoc]
    simp only [tInt, tUChar] at h1 h2 h3 h4
    simp [h1, h2, h3, h4, encodeInt_length, sizeofInt, tInt, tUChar, bind, Option.bind, pure, List.append_assoc]
  have hPairLen : pairBytes.length = 16 := by
    simp [pairBytes, encodeInt_length, sizeofInt, tInt, tUChar]
  have hEnc1 : encodeObj tagPair (.int tInt) (.specified (.int tInt 1)) = some (encodeInt tInt 1) :=
    encodeObj_int tagPair tInt 1 (by simp [inRange, intMin, intMax, intWidthBits, tInt])
  have hEnc17 : encodeObj tagPair (.int tInt) (.specified (.int tInt 17)) = some (encodeInt tInt 17) :=
    encodeObj_int tagPair tInt 17 (by simp [inRange, intMin, intMax, intWidthBits, tInt])
  have hLen1 : (encodeInt tInt 1).length = 4 := encodeInt_length tInt 1
  have hLen17 : (encodeInt tInt 17).length = 4 := encodeInt_length tInt 17
  have hreadX : ∀ h0,
      readBytesFromHeap (writeBytesToHeap h0 (.heap 1) 4 (encodeInt tInt 17))
        (.heap 1) 4 4 = some (encodeInt tInt 17) := fun h0 => by
    simpa [hLen17] using
      (readBytesFromHeap_writeBytesToHeap (h := h0) (aid := .heap 1) (start := 4)
        (bs := encodeInt tInt 17))
  have hreadY : ∀ h0,
      readBytesFromHeap
        (writeBytesToHeap
          (writeBytesToHeap
            (writeBytesToHeap h0 (.heap 1) 0 pairBytes)
            (.heap 1) 4 (encodeInt tInt 1))
          (.heap 1) 4 (encodeInt tInt 17))
        (.heap 1) 8 4 = some (encodeInt tInt 25) := by
    intro h0
    have hEq := readBytesFromHeap_eq (bs := encodeInt tInt 25)
      (h := writeBytesToHeap
        (writeBytesToHeap (writeBytesToHeap h0 (.heap 1) 0 pairBytes) (.heap 1) 4 (encodeInt tInt 1))
        (.heap 1) 4 (encodeInt tInt 17))
      (aid := .heap 1) (start := 8) (by
        intro i hi
        have hi4 : i < 4 := by rw [encodeInt_length] at hi; exact hi
        rw [get?_writeBytesToHeap]
        have hn1 : ¬ ((⟨.heap 1, 8 + i⟩ : ByteLoc).aid = .heap 1 ∧
            4 ≤ 8 + i ∧ 8 + i < 4 + (encodeInt tInt 17).length) := by
          rintro ⟨_, _, hlt⟩; rw [hLen17] at hlt; omega
        rw [ite_eq_right hn1, get?_writeBytesToHeap]
        have hn2 : ¬ ((⟨.heap 1, 8 + i⟩ : ByteLoc).aid = .heap 1 ∧
            4 ≤ 8 + i ∧ 8 + i < 4 + (encodeInt tInt 1).length) := by
          rintro ⟨_, _, hlt⟩; rw [hLen1] at hlt; omega
        rw [ite_eq_right hn2, get?_writeBytesToHeap]
        have hcond : (⟨.heap 1, 8 + i⟩ : ByteLoc).aid = .heap 1 ∧
            0 ≤ 8 + i ∧ 8 + i < 0 + pairBytes.length :=
          ⟨rfl, Nat.zero_le _, by rw [hPairLen]; omega⟩
        rw [ite_eq_left hcond]
        match i, hi4 with
        | 0, _ => simp [pairBytes, encodeInt, encodeNatLE, wrapUnsigned, sizeofInt, tInt, tUChar]
        | 1, _ => simp [pairBytes, encodeInt, encodeNatLE, wrapUnsigned, sizeofInt, tInt, tUChar]
        | 2, _ => simp [pairBytes, encodeInt, encodeNatLE, wrapUnsigned, sizeofInt, tInt, tUChar]
        | 3, _ => simp [pairBytes, encodeInt, encodeNatLE, wrapUnsigned, sizeofInt, tInt, tUChar])
    simpa [show (encodeInt tInt 25).length = 4 by rw [encodeInt_length]; rfl] using hEq
  have hdec17 : decodeObj tagPair (.int tInt) (encodeInt tInt 17) = some (.specified (.int tInt 17)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tInt 17 (by simp [inRange, intMin, intMax, intWidthBits, tInt])
  have hdec25 : decodeObj tagPair (.int tInt) (encodeInt tInt 25) = some (.specified (.int tInt 25)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tInt 25 (by simp [inRange, intMin, intMax, intWidthBits, tInt])
  let p : PtrVal := .obj (.heap 1) (.single (.struct "Pair") []) 0
  let px : PtrVal := .obj (.heap 1) (.single (.struct "Pair") [.field 1]) 0
  let py : PtrVal := .obj (.heap 1) (.single (.struct "Pair") [.field 2]) 0
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 16 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) ⟨.allocated, .heap (some (.struct "Pair")), 16, 8, false⟩
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) (.planned (.struct "Pair"))
    nextStack := 1, nextHeap := 2 }
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.heap 1) 0 pairBytes
    effective := m1.effective.insert (.heap 1) (.established (.struct "Pair")) }
  let m3 : MemState := { m2 with
    heap := writeBytesToHeap m2.heap (.heap 1) 4 (encodeInt tInt 1)
    effective := m2.effective.insert (.heap 1) (.established (.struct "Pair")) }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.heap 1) 4 (encodeInt tInt 17)
    effective := m3.effective.insert (.heap 1) (.established (.struct "Pair")) }
  let m5 : MemState := { m4 with
    heap := tombstoneBytesInHeap m4.heap (.heap 1) 0 16
    life := m4.life.insert (.heap 1) .dead
    effective := m4.effective.erase (.heap 1) }
  have hm1 : mallocHeap tagPair MemState.empty (some (.struct "Pair")) 16 8 = .ok (.heap 1, p, m1) := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, hszP, halP, p, m1]
  have hm2 : storeObj tagPair true m1 p (.struct "Pair") pairInitVal = .ok m2 := by
    simp [storeObj, requireLive, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      pathIsConst, pathIsConst.go, checkEffectiveWrite, resolveEffSubobj, isCharacterType, accessPathOf, hszP, halP, hEncPair, hPairLen, p, m2, bind, Except.bind, pure, Except.pure]
  have hpx : memberShift tagPair m2 p "Pair" "x" = .ok px := by
    simp [memberShift, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      SubobjDomain.elemPath, hltP, findFieldOrd, hszP, p, px, bind, Except.bind, pure, Except.pure]
  have hpy : memberShift tagPair m2 p "Pair" "y" = .ok py := by
    simp [memberShift, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      SubobjDomain.elemPath, hltP, findFieldOrd, hszP, p, py, bind, Except.bind, pure, Except.pure]
  have hm3 : storeObj tagPair true m2 px (.int tInt) (.specified (.int tInt 1)) = .ok m3 := by
    simp [storeObj, requireLive, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      hltP, pathIsConst, pathIsConst.go, checkEffectiveWrite, resolveEffSubobj, accessPathOf, effCompatible, hszI, halI, hEnc1, hLen1, px, m3, bind, Except.bind, pure, Except.pure]
  have hm4 : storeObj tagPair true m3 px (.int tInt) (.specified (.int tInt 17)) = .ok m4 := by
    simp [storeObj, requireLive, m3, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      hltP, pathIsConst, pathIsConst.go, checkEffectiveWrite, resolveEffSubobj, accessPathOf, effCompatible, hszI, halI, hEnc17, hLen17, px, m4, bind, Except.bind, pure, Except.pure]
  have hvx : loadObj tagPair true m4 px (.int tInt) = .ok (.specified (.int tInt 17)) := by
    simp [loadObj, requireLive, m4, m3, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      hltP, checkEffectiveRead, resolveEffSubobj, isNonCharScalar, accessPathOf, effCompatible, hszI, halI, hreadX, hdec17, px, bind, Except.bind, pure, Except.pure]
  have hvy : loadObj tagPair true m4 py (.int tInt) = .ok (.specified (.int tInt 25)) := by
    simp [loadObj, requireLive, m4, m3, m2, m1, ext_get?_insert_self, resolveDomain, resolvePath, resolvePath.go,
      hltP, checkEffectiveRead, resolveEffSubobj, isNonCharScalar, accessPathOf, effCompatible, hszI, halI, hreadY, hdec25, py, bind, Except.bind, pure, Except.pure]
  have hm5 : freeHeap tagPair m4 p = .ok m5 := by
    simp [freeHeap, requireLive, m4, m3, m2, m1, ext_get?_insert_self, ptrPhysOffset,
      resolveDomain, resolvePath, resolvePath.go, hszP, p, m5, bind, Except.bind, pure, Except.pure]
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hm2]; dsimp only [bind, Except.bind]
  rw [hpx]; dsimp only [bind, Except.bind]
  rw [hpy]; dsimp only [bind, Except.bind]
  rw [hm3]; dsimp only [bind, Except.bind]
  rw [hm4]; dsimp only [bind, Except.bind]
  rw [hvx]; dsimp only [bind, Except.bind]
  rw [hvy]; dsimp only [bind, Except.bind]
  rw [hm5]; dsimp only [bind, Except.bind]
  simp only [m2, m5, ext_get?_insert_self]

-- =========================================================================
-- 7. Representation Copy: `memcpyBytes` Preserves `ptrFrag` & Checks Overlap
-- =========================================================================

theorem memcpy_preserves_ptr_provenance :
    (do
      let (_, target, m1) ← mallocHeap [] MemState.empty (some (.int tInt)) 4 4
      let (_, src, m2) ← mallocHeap [] m1 (some (.ptr {} (.int tInt))) 8 8
      let (_, dst, m3) ← mallocHeap [] m2 (some (.ptr {} (.int tInt))) 8 8
      let m4 ← storeObj [] true m3 src (.ptr {} (.int tInt)) (.specified (.ptr target))
      let m5 ← memcpyBytes [] m4 dst src 8
      let v ← loadObj [] true m5 dst (.ptr {} (.int tInt))
      match v with
      | .specified (.ptr p) => .ok (decide (p = target))
      | _ => .error .malformedCore) = Except.ok true := by
  let tgt : PtrVal := .obj (.heap 1) (.single (.int tInt) []) 0
  have hEncP : encodeObj [] (.ptr {} (.int tInt)) (.specified (.ptr tgt)) = some (encodePtr tgt) :=
    encodeObj_ptr [] {} (.int tInt) tgt
  have hPLen : (encodePtr tgt).length = 8 := encodePtr_length tgt
  have hDecP : decodeObj [] (.ptr {} (.int tInt)) (encodePtr tgt) = some (.specified (.ptr tgt)) := by
    rw [decodeObj_ptr]; exact decodePtr_encodePtr tgt
  have hreadSrc : ∀ h0,
      readBytesFromHeap (writeBytesToHeap h0 (.heap 2) 0 (encodePtr tgt))
        (.heap 2) 0 8 = some (encodePtr tgt) := fun h0 => by
    simpa [hPLen] using
      (readBytesFromHeap_writeBytesToHeap (h := h0) (aid := .heap 2) (start := 0) (bs := encodePtr tgt))
  have hreadDst : ∀ h0,
      readBytesFromHeap (writeBytesToHeap h0 (.heap 3) 0 (encodePtr tgt))
        (.heap 3) 0 8 = some (encodePtr tgt) := fun h0 => by
    simpa [hPLen] using
      (readBytesFromHeap_writeBytesToHeap (h := h0) (aid := .heap 3) (start := 0) (bs := encodePtr tgt))
  have h23 : (AllocId.heap 2 : AllocId) ≠ .heap 3 := by decide
  have h32 : (AllocId.heap 3 : AllocId) ≠ .heap 2 := by decide
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 4 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) ⟨.allocated, .heap (some (.int tInt)), 4, 4, false⟩
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) (.planned (.int tInt))
    nextStack := 1, nextHeap := 2 }
  let m2 : MemState := {
    heap := writeBytesToHeap m1.heap (.heap 2) 0 (List.replicate 8 .unspec)
    info := m1.info.insert (.heap 2) ⟨.allocated, .heap (some (.ptr {} (.int tInt))), 8, 8, false⟩
    life := m1.life.insert (.heap 2) .live
    effective := m1.effective.insert (.heap 2) (.planned (.ptr {} (.int tInt)))
    nextStack := 1, nextHeap := 3 }
  let m3 : MemState := {
    heap := writeBytesToHeap m2.heap (.heap 3) 0 (List.replicate 8 .unspec)
    info := m2.info.insert (.heap 3) ⟨.allocated, .heap (some (.ptr {} (.int tInt))), 8, 8, false⟩
    life := m2.life.insert (.heap 3) .live
    effective := m2.effective.insert (.heap 3) (.planned (.ptr {} (.int tInt)))
    nextStack := 1, nextHeap := 4 }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.heap 2) 0 (encodePtr tgt)
    effective := m3.effective.insert (.heap 2) (.established (.ptr {} (.int tInt))) }
  let m5 : MemState := { m4 with
    heap := writeBytesToHeap m4.heap (.heap 3) 0 (encodePtr tgt)
    effective := m4.effective.insert (.heap 3) (.established (.ptr {} (.int tInt))) }
  have hm1 : mallocHeap [] MemState.empty (some (.int tInt)) 4 4 = .ok (.heap 1, tgt, m1) := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, sizeof, sizeofInt, alignof, alignofInt, tInt, m1, tgt]
  have hm2 : mallocHeap [] m1 (some (.ptr {} (.int tInt))) 8 8 =
      .ok (.heap 2, .obj (.heap 2) (.single (.ptr {} (.int tInt)) []) 0, m2) := by
    simp [mallocHeap, initialHeapPtr, sizeof, alignof, m1, m2]
  have hm3 : mallocHeap [] m2 (some (.ptr {} (.int tInt))) 8 8 =
      .ok (.heap 3, .obj (.heap 3) (.single (.ptr {} (.int tInt)) []) 0, m3) := by
    simp [mallocHeap, initialHeapPtr, sizeof, alignof, m2, m3]
  have hst4 : storeObj [] true m3 (.obj (.heap 2) (.single (.ptr {} (.int tInt)) []) 0)
      (.ptr {} (.int tInt)) (.specified (.ptr tgt)) = .ok m4 := by
    have hl2 : m3.life.get? (.heap 2) = some .live := by
      dsimp only [m3, m2]; rw [ext_get?_insert_ne _ _ h32, ext_get?_insert_self]
    have hi2 : m3.info.get? (.heap 2) = some ⟨.allocated, .heap (some (.ptr {} (.int tInt))), 8, 8, false⟩ := by
      dsimp only [m3, m2]; rw [ext_get?_insert_ne _ _ h32, ext_get?_insert_self]
    have he2 : m3.effective[AllocId.heap 2]? = some (.planned (.ptr {} (.int tInt))) := by
      rw [← Std.ExtTreeMap.get?_eq_getElem?]
      dsimp only [m3, m2]; rw [ext_get?_insert_ne _ _ h32, ext_get?_insert_self]
    simp only [storeObj, requireLive, hl2, hi2]
    simp [he2, resolveDomain, resolvePath, resolvePath.go, pathIsConst, pathIsConst.go,
      checkEffectiveWrite, resolveEffSubobj, isCharacterType, accessPathOf,
      sizeof, alignof, hEncP, hPLen, m4, bind, Except.bind, pure, Except.pure]
  have hcp5 : memcpyBytes [] m4 (.obj (.heap 3) (.single (.ptr {} (.int tInt)) []) 0)
      (.obj (.heap 2) (.single (.ptr {} (.int tInt)) []) 0) 8 = .ok m5 := by
    have hl2 : m4.life.get? (.heap 2) = some .live := by
      dsimp only [m4, m3, m2]; rw [ext_get?_insert_ne _ _ h32, ext_get?_insert_self]
    have hi2 : m4.info.get? (.heap 2) = some ⟨.allocated, .heap (some (.ptr {} (.int tInt))), 8, 8, false⟩ := by
      dsimp only [m4, m3, m2]; rw [ext_get?_insert_ne _ _ h32, ext_get?_insert_self]
    have hl3 : m4.life.get? (.heap 3) = some .live := by
      dsimp only [m4, m3]; rw [ext_get?_insert_self]
    have hi3 : m4.info.get? (.heap 3) = some ⟨.allocated, .heap (some (.ptr {} (.int tInt))), 8, 8, false⟩ := by
      dsimp only [m4, m3]; rw [ext_get?_insert_self]
    have he2 : m4.effective[AllocId.heap 2]? = some (.established (.ptr {} (.int tInt))) := by
      rw [← Std.ExtTreeMap.get?_eq_getElem?]
      dsimp only [m4]; rw [ext_get?_insert_self]
    have he3 : m4.effective[AllocId.heap 3]? = some (.planned (.ptr {} (.int tInt))) := by
      rw [← Std.ExtTreeMap.get?_eq_getElem?]
      dsimp only [m4]; rw [ext_get?_insert_ne _ _ h23]; dsimp only [m3]; rw [ext_get?_insert_self]
    have hreadM4 : readBytesFromHeap m4.heap (.heap 2) 0 8 = some (encodePtr tgt) := hreadSrc m3.heap
    simp only [memcpyBytes, memmoveBytes, requireLive, hl2, hi2, hl3, hi3]
    simp [he2, he3, hreadM4, ptrPhysOffset, resolveDomain, resolvePath, resolvePath.go, rangesOverlap,
      sizeof, show alignof [] (.ptr {} (.int tInt)) = 8 from rfl, copyEffFor,
      m4, m5, bind, Except.bind, pure, Except.pure]
  have hld : loadObj [] true m5 (.obj (.heap 3) (.single (.ptr {} (.int tInt)) []) 0)
      (.ptr {} (.int tInt)) = .ok (.specified (.ptr tgt)) := by
    simp [loadObj, requireLive, m5, m4, m3, ext_get?_insert_self, resolveDomain, resolvePath,
      resolvePath.go, checkEffectiveRead, resolveEffSubobj, isNonCharScalar, accessPathOf, effCompatible, sizeof, alignof,
      hreadDst, hDecP, bind, Except.bind, pure, Except.pure]
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hm2]; dsimp only [bind, Except.bind]
  rw [hm3]; dsimp only [bind, Except.bind]
  rw [hst4]; dsimp only [bind, Except.bind]
  rw [hcp5]; dsimp only [bind, Except.bind]
  rw [hld]; dsimp only [bind, Except.bind]
  simp

theorem memcpy_overlap_faults :
    (do
      let (_, buf, m1) ← mallocHeap [] MemState.empty none 8 8
      let p2 ← arrayShift [] m1 buf 2
      memcpyBytes [] m1 p2 buf 4) = Except.error .invalidPointer := by
  rfl

theorem memmove_overlap_succeeds :
    (do
      let (_, buf, m1) ← mallocHeap [] MemState.empty none 8 8
      let p0 := buf
      let p1 ← arrayShift [] m1 buf 1
      let p2 ← arrayShift [] m1 buf 2
      let m2 ← storeObj [] false m1 p0 (.int tUChar) (.specified (.int tUChar 10))
      let m3 ← storeObj [] false m2 p1 (.int tUChar) (.specified (.int tUChar 20))
      let m4 ← storeObj [] false m3 p2 (.int tUChar) (.specified (.int tUChar 30))
      let m5 ← memmoveBytes [] m4 p1 p0 3
      let v1 ← loadObj [] false m5 p1 (.int tUChar)
      let v2 ← loadObj [] false m5 p2 (.int tUChar)
      .ok (v1, v2)) =
      Except.ok (.specified (.int tUChar 10), .specified (.int tUChar 20)) := by
  have hEnc10 : encodeObj [] (.int tUChar) (.specified (.int tUChar 10)) = some [.byte 10] := by
    rw [encodeObj_int _ _ _ (by simp [inRange, intMin, intMax, intWidthBits, tUChar])]; rfl
  have hEnc20 : encodeObj [] (.int tUChar) (.specified (.int tUChar 20)) = some [.byte 20] := by
    rw [encodeObj_int _ _ _ (by simp [inRange, intMin, intMax, intWidthBits, tUChar])]; rfl
  have hEnc30 : encodeObj [] (.int tUChar) (.specified (.int tUChar 30)) = some [.byte 30] := by
    rw [encodeObj_int _ _ _ (by simp [inRange, intMin, intMax, intWidthBits, tUChar])]; rfl
  have hDec10 : decodeObj [] (.int tUChar) [.byte 10] = some (.specified (.int tUChar 10)) := by
    rw [decodeObj_int]; rfl
  have hDec20 : decodeObj [] (.int tUChar) [.byte 20] = some (.specified (.int tUChar 20)) := by
    rw [decodeObj_int]; rfl
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) ⟨.allocated, .heap none, 8, 8, false⟩
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) .untyped
    nextStack := 1, nextHeap := 2 }
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.heap 1) 0 [.byte 10]
    effective := m1.effective.insert (.heap 1) .untyped }
  let m3 : MemState := { m2 with
    heap := writeBytesToHeap m2.heap (.heap 1) 1 [.byte 20]
    effective := m2.effective.insert (.heap 1) .untyped }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.heap 1) 2 [.byte 30]
    effective := m3.effective.insert (.heap 1) .untyped }
  let m5 : MemState := { m4 with
    heap := writeBytesToHeap m4.heap (.heap 1) 1 [.byte 10, .byte 20, .byte 30]
    effective := m4.effective.insert (.heap 1) .untyped }
  have hm1 : mallocHeap [] MemState.empty none 8 8 =
      .ok (.heap 1, .obj (.heap 1) (.raw 8) 0, m1) := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, m1]
  have hp1 : arrayShift [] m1 (.obj (.heap 1) (.raw 8) 0) 1 = .ok (.obj (.heap 1) (.raw 8) 1) := by
    simp [arrayShift, requireLive, m1, ext_get?_insert_self, resolveDomain, bind, Except.bind, pure, Except.pure]
  have hp2 : arrayShift [] m1 (.obj (.heap 1) (.raw 8) 0) 2 = .ok (.obj (.heap 1) (.raw 8) 2) := by
    simp [arrayShift, requireLive, m1, ext_get?_insert_self, resolveDomain, bind, Except.bind, pure, Except.pure]
  have hst2 : storeObj [] false m1 (.obj (.heap 1) (.raw 8) 0) (.int tUChar) (.specified (.int tUChar 10)) = .ok m2 := by
    simp only [storeObj, hEnc10]
    simp [requireLive, m1, ext_get?_insert_self, resolveDomain, pathIsConst, pathIsConst.go, checkEffectiveWrite,
      isCharacterType, sizeof, sizeofInt, alignof, alignofInt, tUChar, m2, bind, Except.bind, pure, Except.pure]
  have hst3 : storeObj [] false m2 (.obj (.heap 1) (.raw 8) 1) (.int tUChar) (.specified (.int tUChar 20)) = .ok m3 := by
    simp only [storeObj, hEnc20]
    simp [requireLive, m2, m1, ext_get?_insert_self, resolveDomain, pathIsConst, pathIsConst.go, checkEffectiveWrite,
      isCharacterType, sizeof, sizeofInt, alignof, alignofInt, tUChar, m3, bind, Except.bind, pure, Except.pure]
  have hst4 : storeObj [] false m3 (.obj (.heap 1) (.raw 8) 2) (.int tUChar) (.specified (.int tUChar 30)) = .ok m4 := by
    simp only [storeObj, hEnc30]
    simp [requireLive, m3, m2, m1, ext_get?_insert_self, resolveDomain, pathIsConst, pathIsConst.go, checkEffectiveWrite,
      isCharacterType, sizeof, sizeofInt, alignof, alignofInt, tUChar, m4, bind, Except.bind, pure, Except.pure]
  have hsnap : readBytesFromHeap m4.heap (.heap 1) 0 3 = some [.byte 10, .byte 20, .byte 30] := by
    have hEq := readBytesFromHeap_eq (bs := [.byte 10, .byte 20, .byte 30])
      (h := m4.heap) (aid := .heap 1) (start := 0) (by
        intro i hi
        match i, hi with
        | 0, _ =>
          change (writeBytesToHeap (writeBytesToHeap (writeBytesToHeap m1.heap (.heap 1) 0 [.byte 10]) (.heap 1) 1 [.byte 20]) (.heap 1) 2 [.byte 30]).get? ⟨.heap 1, 0⟩ = some (some (.byte 10))
          rw [get?_writeBytesToHeap, ite_eq_right (by decide), get?_writeBytesToHeap, ite_eq_right (by decide), get?_writeBytesToHeap, ite_eq_left (by decide)]
          rfl
        | 1, _ =>
          change (writeBytesToHeap (writeBytesToHeap m2.heap (.heap 1) 1 [.byte 20]) (.heap 1) 2 [.byte 30]).get? ⟨.heap 1, 1⟩ = some (some (.byte 20))
          rw [get?_writeBytesToHeap, ite_eq_right (by decide), get?_writeBytesToHeap, ite_eq_left (by decide)]
          rfl
        | 2, _ =>
          change (writeBytesToHeap m3.heap (.heap 1) 2 [.byte 30]).get? ⟨.heap 1, 2⟩ = some (some (.byte 30))
          rw [get?_writeBytesToHeap, ite_eq_left (by decide)]
          rfl)
    simpa using hEq
  have hmm5 : memmoveBytes [] m4 (.obj (.heap 1) (.raw 8) 1) (.obj (.heap 1) (.raw 8) 0) 3 = .ok m5 := by
    have hl : m4.life.get? (.heap 1) = some .live := by dsimp only [m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have hi : m4.info.get? (.heap 1) = some ⟨.allocated, .heap none, 8, 8, false⟩ := by dsimp only [m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have he : m4.effective[AllocId.heap 1]? = some .untyped := by
      rw [← Std.ExtTreeMap.get?_eq_getElem?]
      dsimp only [m4, m3, m2, m1]; exact ext_get?_insert_self ..
    simp only [memmoveBytes, requireLive, hl, hi]
    simp [he, hsnap, ptrPhysOffset, resolveDomain, copyEffFor, m5, bind, Except.bind, pure, Except.pure]
  have hr1 : readBytesFromHeap m5.heap (.heap 1) 1 1 = some [.byte 10] := by
    have hEq := readBytesFromHeap_eq (bs := [.byte 10]) (h := m5.heap) (aid := .heap 1) (start := 1) (by
      intro i hi; match i, hi with
      | 0, _ =>
        change (writeBytesToHeap m4.heap (.heap 1) 1 [.byte 10, .byte 20, .byte 30]).get? ⟨.heap 1, 1⟩ = some (some (.byte 10))
        rw [get?_writeBytesToHeap, ite_eq_left (by decide)]
        rfl)
    simpa using hEq
  have hr2 : readBytesFromHeap m5.heap (.heap 1) 2 1 = some [.byte 20] := by
    have hEq := readBytesFromHeap_eq (bs := [.byte 20]) (h := m5.heap) (aid := .heap 1) (start := 2) (by
      intro i hi; match i, hi with
      | 0, _ =>
        change (writeBytesToHeap m4.heap (.heap 1) 1 [.byte 10, .byte 20, .byte 30]).get? ⟨.heap 1, 2⟩ = some (some (.byte 20))
        rw [get?_writeBytesToHeap, ite_eq_left (by decide)]
        rfl)
    simpa using hEq
  have hv1 : loadObj [] false m5 (.obj (.heap 1) (.raw 8) 1) (.int tUChar) = .ok (.specified (.int tUChar 10)) := by
    have hl : m5.life.get? (.heap 1) = some .live := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have hi : m5.info.get? (.heap 1) = some ⟨.allocated, .heap none, 8, 8, false⟩ := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have he : m5.effective.get? (.heap 1) = some .untyped := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have _ := he
    simp only [loadObj, requireLive, hl, hi, bind, Except.bind, resolveDomain,
      checkEffectiveRead, isCharacterType, show sizeof [] (.int tUChar) = 1 from rfl,
      show alignof [] (.int tUChar) = 1 from rfl, show (8 : Nat) > 0 by omega,
      show ¬ ((1 : Nat) ≥ 8) by omega, show (1 == 0) = false from rfl,
      show (0 + 1 * 1) = 1 from rfl, show ¬ ((1 : Nat) + 1 > 8) by omega,
      show (1 % max 1 1 != 0) = false from rfl,
      show (!false || tUChar.rank == IntRank.char) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [hr1]; dsimp only; rw [hDec10]
  have hv2 : loadObj [] false m5 (.obj (.heap 1) (.raw 8) 2) (.int tUChar) = .ok (.specified (.int tUChar 20)) := by
    have hl : m5.life.get? (.heap 1) = some .live := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have hi : m5.info.get? (.heap 1) = some ⟨.allocated, .heap none, 8, 8, false⟩ := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have he : m5.effective.get? (.heap 1) = some .untyped := by dsimp only [m5, m4, m3, m2, m1]; exact ext_get?_insert_self ..
    have _ := he
    simp only [loadObj, requireLive, hl, hi, bind, Except.bind, resolveDomain,
      checkEffectiveRead, isCharacterType, show sizeof [] (.int tUChar) = 1 from rfl,
      show alignof [] (.int tUChar) = 1 from rfl, show (8 : Nat) > 0 by omega,
      show ¬ ((2 : Nat) ≥ 8) by omega, show (1 == 0) = false from rfl,
      show (0 + 2 * 1) = 2 from rfl, show ¬ ((2 : Nat) + 1 > 8) by omega,
      show (2 % max 1 1 != 0) = false from rfl,
      show (!false || tUChar.rank == IntRank.char) = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [hr2]; dsimp only; rw [hDec20]
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hp1]; dsimp only [bind, Except.bind]
  rw [hp2]; dsimp only [bind, Except.bind]
  rw [hst2]; dsimp only [bind, Except.bind]
  rw [hst3]; dsimp only [bind, Except.bind]
  rw [hst4]; dsimp only [bind, Except.bind]
  rw [hmm5]; dsimp only [bind, Except.bind]
  rw [hv1]; dsimp only [bind, Except.bind]
  rw [hv2]

theorem raw_nonzero_cannot_forge_ptr :
    decodePtr [.byte 1, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0] = none :=
  raw_bytes_cannot_forge_ptr 1 0 0 0 0 0 0 0 (by decide)

-- =========================================================================
-- 8. End-to-End `MemWF` Preservation Across Full Lifecycle
-- =========================================================================

theorem memwf_full_lifecycle
    {m1 m2 m3 m4 m5 : MemState} {a1 a2 : AllocId} {p1 p2 : PtrVal}
    (h1 : mallocHeap tagPair MemState.empty (some (.struct "Pair")) 16 8 = .ok (a1, p1, m1))
    (h2 : mallocHeap tagPair m1 (some (.struct "Pair")) 16 8 = .ok (a2, p2, m2))
    (h3 : storeObj tagPair true m2 p1 (.struct "Pair") pairInitVal = .ok m3)
    (h4 : memcpyBytes tagPair m3 p2 p1 16 = .ok m4)
    (h5 : freeHeap tagPair m4 p1 = .ok m5) :
    MemWF tagPair m5 := by
  have w1 := MemWF_mallocHeap (MemWF_empty tagPair) h1
  have w2 := MemWF_mallocHeap w1 h2
  have w3 := MemWF_storeObj w2 h3
  have w4 := MemWF_memcpyBytes w3 h4
  exact MemWF_freeHeap w4 h5

#print axioms subobject_one_past_and_oob
#print axioms matrix_inbounds_and_oob
#print axioms ptr_diff_distinct_members_faults
#print axioms ptr_cmp_struct_siblings_ok
#print axioms ptr_diff_same_array_ok
#print axioms free_null_noop
#print axioms use_after_free_eq_cmp_faults
#print axioms double_free_faults
#print axioms misaligned_ptr_conv_faults
#print axioms strict_aliasing_long_as_int_faults
#print axioms strict_aliasing_padded_pair_workflow
#print axioms memcpy_preserves_ptr_provenance
#print axioms memcpy_overlap_faults
#print axioms memmove_overlap_succeeds
#print axioms raw_nonzero_cannot_forge_ptr
#print axioms memwf_full_lifecycle
#print axioms decodeInt_encodeInt
#print axioms decodePtr_encodePtr

-- =========================================================================
-- 9. Regression Suite (Strict Aliasing, Casts, Unions, FAM, Bounds, _Bool)
-- =========================================================================

def tagAB : TagEnv := [
  ("A", computeStructLayout [] [("t", .int tInt), ("x", .int tInt)]),
  ("B", computeStructLayout [] [("t", .int tLong), ("x", .int tInt)])
]


/-- Incompatible struct field ordinals at different byte offsets cannot alias. -/
theorem struct_ordinal_aliasing_rejected :
    (do
      let (_, p, m1) ← mallocHeap tagAB MemState.empty none 16 8
      let pb ← convPtr tagAB m1 (.struct "B") p
      let m2 ← storeObj tagAB true m1 pb (.struct "B")
        (.specified (.struct [.specified (.int tLong 10), .specified (.int tInt 20)]))
      let pa ← convPtr tagAB m2 (.struct "A") p
      let pax ← memberShift tagAB m2 pa "A" "x"
      loadObj tagAB true m2 pax (.int tInt)) = Except.error .effectiveType := by
  let p : PtrVal := .obj (.heap 1) (.raw 16) 0
  let pb : PtrVal := .obj (.heap 1) (.single (.struct "B") []) 0
  let pa : PtrVal := .obj (.heap 1) (.array (.array (.struct "A") (some 2)) []) 0
  let pax : PtrVal := .obj (.heap 1) (.single (.array (.struct "A") (some 2)) [.index 0, .field 1]) 0
  let vB : LoadedVal := .specified (.struct [.specified (.int tLong 10), .specified (.int tInt 20)])
  let bsB : List MemByte := encodeInt tLong 10 ++ encodeInt tInt 20 ++ List.replicate 4 .unspec
  let am1 : AllocMeta := ⟨.allocated, .heap none, 16, 8, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 16 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) am1
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) .untyped
    nextStack := 1, nextHeap := 2 }
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.heap 1) 0 bsB
    effective := m1.effective.insert (.heap 1) (.established (.struct "B")) }
  have hEncB : encodeObj tagAB (.struct "B") vB = some bsB := by
    have hLkB : lookupTag tagAB "B" = some (TagDef.structDef
        [⟨"t", .int tLong, 0, false⟩, ⟨"x", .int tInt, 8, false⟩] none 16 8) := by decide
    have htd : typeDepth tagAB (.struct "B") = 2 := by
      change typeDepthAux 3 tagAB (.struct "B") = 2
      unfold typeDepthAux; rw [hLkB]; simp [typeDepthAux]
    have hL10 : (encodeInt tLong 10).length = 8 := encodeInt_length tLong 10
    have hL20 : (encodeInt tInt 20).length = 4 := encodeInt_length tInt 20
    have hR10 : inRange tLong 10 = true := by decide
    have hR20 : inRange tInt 20 = true := by decide
    rw [encodeObj, htd]
    simp [encodeObjAux, encodeStructFieldsAux, hLkB, hR10, hR20, hL10, hL20,
      vB, bsB, bind, Option.bind]
  have hLenB : bsB.length = 16 := by
    simp [bsB, encodeInt_length, sizeofInt, tLong, tInt]
  have hSzA : sizeof tagAB (.struct "A") = 8 := by decide
  have hAlA : alignof tagAB (.struct "A") = 4 := by decide
  have hSzB : sizeof tagAB (.struct "B") = 16 := by decide
  have hAlB : alignof tagAB (.struct "B") = 8 := by decide
  have hSzI : sizeof tagAB (.int tInt) = 4 := by decide
  have hAlI : alignof tagAB (.int tInt) = 4 := by decide
  have hResB : resolveDomain tagAB (.single (.struct "B") []) = some ⟨0, .struct "B", 16, 1⟩ := by decide
  have hResA : resolveDomain tagAB (.array (.array (.struct "A") (some 2)) []) = some ⟨0, .struct "A", 8, 2⟩ := by decide
  have hResAx : resolveDomain tagAB (.single (.array (.struct "A") (some 2)) [.index 0, .field 1]) = some ⟨4, .int tInt, 4, 1⟩ := by decide
  have hLkA : lookupTag tagAB "A" = some (TagDef.structDef
      [⟨"t", .int tInt, 0, false⟩, ⟨"x", .int tInt, 4, false⟩] none 8 4) := by decide
  have hEffB : resolveEffSubobj tagAB (.struct "B") [.index 0, .field 1] 4 (.int tInt) = false := by decide
  have hncB : isCharacterType (.struct "B") = false := by decide
  have hncA : isCharacterType (.struct "A") = false := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hreq1 : requireLive m1 (.heap 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
  have hreq2 : requireLive m2 (.heap 1) = .ok am1 := by simp [requireLive, m2, m1, ext_get?_insert_self]
  have hCW : checkEffectiveWrite tagAB true m1 (.heap 1) am1 [] 0 (.struct "B") =
      .ok (.established (.struct "B")) := by
    simp [checkEffectiveWrite, m1, ext_get?_insert_self, hncB, hSzB, hAlB, am1]
  have hEffErr : checkEffectiveRead tagAB true m2 (.heap 1) [.index 0, .field 1] 4 (.int tInt) =
      .error .effectiveType := by
    simp [checkEffectiveRead, m2, ext_get?_insert_self, hncI, hEffB]
  have hm1 : mallocHeap tagAB MemState.empty none 16 8 = .ok (.heap 1, p, m1) := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, p, m1, am1]
  have hpb : convPtr tagAB m1 (.struct "B") p = .ok pb := by
    simp only [convPtr, hreq1, resolveDomain, hSzB, hAlB, hncB, p, pb, bind, Except.bind]
    simp [am1]
  have hm2 : storeObj tagAB true m1 pb (.struct "B") vB = .ok m2 := by
    simp only [storeObj, hreq1, hResB, accessPathOf, pathIsConst, pathIsConst.go,
      hCW, hSzB, hAlB, hEncB, hLenB, pb, bind, Except.bind]
    simp [m2, am1]
  have hpa : convPtr tagAB m2 (.struct "A") p = .ok pa := by
    simp only [convPtr, hreq2, resolveDomain, hSzA, hAlA, hncA, p, pa, bind, Except.bind]
    simp [am1]
  have hpax : memberShift tagAB m2 pa "A" "x" = .ok pax := by
    simp only [memberShift, hreq2, hResA, hLkA, findFieldOrd,
      SubobjDomain.elemPath, SubobjDomain.basePath, pa, pax, bind, Except.bind]
    simp
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hpb]; dsimp only [bind, Except.bind]
  rw [hm2]; dsimp only [bind, Except.bind]
  rw [hpa]; dsimp only [bind, Except.bind]
  rw [hpax]; dsimp only [bind, Except.bind]
  simp only [loadObj, hreq2, hResAx, accessPathOf, hEffErr, hSzI, hAlI, pax, bind, Except.bind]
  simp [am1]

/-- `(int *)(unsigned char *)a` restores the array domain for subtraction and indexing. -/
theorem char_roundtrip_restores_array_domain :
    (do
      let arrTy := CType.array (.int tInt) (some 2)
      let (_, p, m1) ← createStack [] MemState.empty arrTy
      let a ← arrayDecay [] m1 p
      let c ← convPtr [] m1 (.int tUChar) a
      let p' ← convPtr [] m1 (.int tInt) c
      let p1 ← arrayShift [] m1 p' 1
      let d ← ptrDiff [] m1 p1 a
      pure d) = Except.ok 1 := by
  let arrTy := CType.array (.int tInt) (some 2)
  let p : PtrVal := .obj (.stack 1) (.single arrTy []) 0
  let a : PtrVal := .obj (.stack 1) (.array arrTy []) 0
  let c : PtrVal := .obj (.stack 1) (.repr arrTy []) 0
  let p' : PtrVal := .obj (.stack 1) (.array arrTy []) 0
  let p1 : PtrVal := .obj (.stack 1) (.array arrTy []) 1
  let am1 : AllocMeta := ⟨.automatic, .declared arrTy, 8, 4, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared arrTy)
    nextStack := 2, nextHeap := 1 }
  have hSzArr : sizeof [] arrTy = 8 := by decide
  have hAlArr : alignof [] arrTy = 4 := by decide
  have hSzI : sizeof [] (.int tInt) = 4 := by decide
  have hAlI : alignof [] (.int tInt) = 4 := by decide
  have hResS : resolveDomain [] (.single arrTy []) = some ⟨0, arrTy, 8, 1⟩ := by decide
  have hResA : resolveDomain [] (.array arrTy []) = some ⟨0, .int tInt, 4, 2⟩ := by decide
  have hResR : resolveDomain [] (.repr arrTy []) = some ⟨0, .int tUChar, 1, 8⟩ := by decide
  have hRP : resolvePath [] arrTy [] = some (0, arrTy) := by decide
  have hchC : isCharacterType (.int tUChar) = true := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hreq1 : requireLive m1 (.stack 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
  have hm1 : createStack [] MemState.empty arrTy = .ok (.stack 1, p, m1) := by
    simp [createStack, initialDeclaredPtr, MemState.empty, hSzArr, hAlArr, p, m1, am1]
  have ha : arrayDecay [] m1 p = .ok a := by
    simp only [arrayDecay, hreq1, hResS, SubobjDomain.elemPath, arrTy, p, a, bind, Except.bind]
    simp
  have hc : convPtr [] m1 (.int tUChar) a = .ok c := by
    simp only [convPtr, hreq1, hResA, SubobjDomain.elemPath, hchC, arrTy, a, c, bind, Except.bind]
    simp
  have hp' : convPtr [] m1 (.int tInt) c = .ok p' := by
    simp only [convPtr, hreq1, hResR, hRP, hSzI, hAlI, SubobjDomain.elemPath, hncI,
      arrTy, c, p', bind, Except.bind]
    simp
  have hp1 : arrayShift [] m1 p' 1 = .ok p1 := by
    simp only [arrayShift, hreq1, hResA, p', p1, bind, Except.bind]
    simp
  have hd : ptrDiff [] m1 p1 a = .ok 1 := by
    have hIR : inRange tPtrdiff (1 : Int) = true := by decide
    simp only [ptrDiff, hreq1, hResA, p1, a, bind, Except.bind]
    simp [hIR]
  dsimp only
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [ha]; dsimp only [bind, Except.bind]
  rw [hc]; dsimp only [bind, Except.bind]
  rw [hp']; dsimp only [bind, Except.bind]
  rw [hp1]; dsimp only [bind, Except.bind]
  rw [hd]

/-- Struct first-member interconvertibility (ISO C11 §6.7.2.1p15). -/
theorem struct_first_member_roundtrip :
    let te : TagEnv := [("S", computeStructLayout [] [("x", .int tInt), ("y", .int tInt)])]
    (do
      let (_, ps, m1) ← createStack te MemState.empty (.struct "S")
      let pi ← convPtr te m1 (.int tInt) ps
      let m2 ← storeObj te true m1 pi (.int tInt) (.specified (.int tInt 77))
      let ps' ← convPtr te m2 (.struct "S") pi
      let px ← memberShift te m2 ps' "S" "x"
      loadObj te true m2 px (.int tInt)) = Except.ok (.specified (.int tInt 77)) := by
  let te : TagEnv := [("S", computeStructLayout [] [("x", .int tInt), ("y", .int tInt)])]
  let ps : PtrVal := .obj (.stack 1) (.single (.struct "S") []) 0
  let pi : PtrVal := .obj (.stack 1) (.single (.struct "S") [.field 0]) 0
  let am1 : AllocMeta := ⟨.automatic, .declared (.struct "S"), 8, 4, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.struct "S"))
    nextStack := 2, nextHeap := 1 }
  let bs77 := encodeInt tInt 77
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.stack 1) 0 bs77
    effective := m1.effective.insert (.stack 1) (.declared (.struct "S")) }
  have hSzS : sizeof te (.struct "S") = 8 := by decide
  have hAlS : alignof te (.struct "S") = 4 := by decide
  have hSzI : sizeof te (.int tInt) = 4 := by decide
  have hAlI : alignof te (.int tInt) = 4 := by decide
  have hResS : resolveDomain te (.single (.struct "S") []) = some ⟨0, .struct "S", 8, 1⟩ := by decide
  have hResI : resolveDomain te (.single (.struct "S") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  have hRP0 : resolvePath te (.struct "S") [] = some (0, .struct "S") := by decide
  have hFldX : lookupField te "S" "x" = some (0, .int tInt) := by decide
  have hLkS : lookupTag te "S" = some (TagDef.structDef
      [⟨"x", .int tInt, 0, false⟩, ⟨"y", .int tInt, 4, false⟩] none 8 4) := by decide
  have hNC : pathIsConst te (.declared (.struct "S")) [.field 0] = false := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hncS : isCharacterType (.struct "S") = false := by decide
  have hEffOk : resolveEffSubobj te (.struct "S") [.field 0] 0 (.int tInt) = true := by decide
  have hEnc77 : encodeObj te (.int tInt) (.specified (.int tInt 77)) = some bs77 :=
    encodeObj_int te tInt 77 (by decide)
  have hLen77 : bs77.length = 4 := encodeInt_length tInt 77
  have hDec77 : decodeObj te (.int tInt) bs77 = some (.specified (.int tInt 77)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tInt 77 (by decide)
  have hRead77 : readBytesFromHeap m2.heap (.stack 1) 0 4 = some bs77 := by
    simpa [hLen77] using (readBytesFromHeap_writeBytesToHeap (h := m1.heap) (aid := .stack 1) (start := 0) (bs := bs77))
  have hCW : checkEffectiveWrite te true m1 (.stack 1) am1 [.field 0] 0 (.int tInt) =
      .ok (.declared (.struct "S")) := by
    simp [checkEffectiveWrite, m1, ext_get?_insert_self, hncI, hEffOk]
  have hCR : checkEffectiveRead te true m2 (.stack 1) [.field 0] 0 (.int tInt) = .ok () := by
    simp [checkEffectiveRead, m2, m1, ext_get?_insert_self, hncI, hEffOk]
  have hreq1 : requireLive m1 (.stack 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
  have hreq2 : requireLive m2 (.stack 1) = .ok am1 := by simp [requireLive, m2, m1, ext_get?_insert_self]
  have hm1 : createStack te MemState.empty (.struct "S") = .ok (.stack 1, ps, m1) := by
    simp [createStack, initialDeclaredPtr, MemState.empty, hSzS, hAlS, ps, m1, am1]
  have hCompat1 : typesCompatible (.struct "S") (.int tInt) = false := by decide
  have hCompat2 : typesCompatible (.int tInt) (.struct "S") = false := by decide
  have hpi : convPtr te m1 (.int tInt) ps = .ok pi := by
    simp only [convPtr, hreq1, hResS, hRP0, hLkS, hSzI, hAlI, hCompat1,
      SubobjDomain.elemPath, SubobjDomain.basePath, hncI, ps, pi, bind, Except.bind]
    simp [hSzI, hAlI]
  have hm2 : storeObj te true m1 pi (.int tInt) (.specified (.int tInt 77)) = .ok m2 := by
    have hNC' : pathIsConst te am1.origin [.field 0] = false := hNC
    simp only [storeObj, hreq1, hResI, accessPathOf,
      hNC', hCW, hSzI, hAlI, hEnc77, hLen77, pi, bind, Except.bind]
    simp [m2, am1]
  have hps' : convPtr te m2 (.struct "S") pi = .ok ps := by
    have hRPF : resolvePath te (.struct "S") [.field 0] = some (0, .int tInt) := by decide
    simp only [convPtr, hreq2, hResI, hRPF, hLkS, hSzS, hAlS, hCompat2,
      SubobjDomain.elemPath, SubobjDomain.basePath, hncS, pi, ps, bind, Except.bind]
    simp [hRP0, hSzS, hAlS]
  have hpx : memberShift te m2 ps "S" "x" = .ok pi := by
    simp only [memberShift, hreq2, hResS, hLkS, findFieldOrd,
      SubobjDomain.elemPath, SubobjDomain.basePath, ps, pi, bind, Except.bind]
    simp
  change (do
    let (_, ps, m1) ← createStack te MemState.empty (.struct "S")
    let pi ← convPtr te m1 (.int tInt) ps
    let m2 ← storeObj te true m1 pi (.int tInt) (.specified (.int tInt 77))
    let ps' ← convPtr te m2 (.struct "S") pi
    let px ← memberShift te m2 ps' "S" "x"
    loadObj te true m2 px (.int tInt)) = Except.ok (.specified (.int tInt 77))
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hpi]; dsimp only [bind, Except.bind]
  rw [hm2]; dsimp only [bind, Except.bind]
  rw [hps']; dsimp only [bind, Except.bind]
  rw [hpx]; dsimp only [bind, Except.bind]
  simp only [loadObj, hreq2, hResI, accessPathOf,
    hCR, isNonCharScalar, hSzI, pi, bind, Except.bind]
  simp [hRead77, hDec77, am1]

/-- Union member write and read succeed; flexible array member accesses allocated tail. -/
theorem union_and_fam_work :
    let teU : TagEnv := [("U", computeUnionLayout [] [("i", .int tInt), ("u", .int tUInt)])]
    let teF : TagEnv := [("F", computeStructLayout [] [("n", .int tInt), ("data", .array (.int tInt) none)])]
    ((do
      let (_, pu, m1) ← createStack teU MemState.empty (.union "U")
      let pi ← memberShift teU m1 pu "U" "i"
      let m2 ← storeObj teU true m1 pi (.int tInt) (.specified (.int tInt 55))
      loadObj teU true m2 pi (.int tInt)) = Except.ok (.specified (.int tInt 55))) ∧
    ((do
      let (_, pf, m1) ← mallocHeap teF MemState.empty (some (.struct "F")) 12 4
      let pd ← memberShift teF m1 pf "F" "data"
      let p1 ← arrayShift teF m1 pd 1
      let m2 ← storeObj teF true m1 p1 (.int tInt) (.specified (.int tInt 88))
      loadObj teF true m2 p1 (.int tInt)) = Except.ok (.specified (.int tInt 88))) := by
  constructor
  · let teU : TagEnv := [("U", computeUnionLayout [] [("i", .int tInt), ("u", .int tUInt)])]
    let pu : PtrVal := .obj (.stack 1) (.single (.union "U") []) 0
    let pi : PtrVal := .obj (.stack 1) (.single (.union "U") [.field 0]) 0
    let am1 : AllocMeta := ⟨.automatic, .declared (.union "U"), 4, 4, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 4 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
      life := ({} : AllocMapF Life).insert (.stack 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.union "U"))
      nextStack := 2, nextHeap := 1 }
    let bs55 := encodeInt tInt 55
    let m2 : MemState := { m1 with
      heap := writeBytesToHeap m1.heap (.stack 1) 0 bs55
      effective := m1.effective.insert (.stack 1) (.declared (.union "U")) }
    have hSzU : sizeof teU (.union "U") = 4 := by decide
    have hAlU : alignof teU (.union "U") = 4 := by decide
    have hSzI : sizeof teU (.int tInt) = 4 := by decide
    have hAlI : alignof teU (.int tInt) = 4 := by decide
    have hResU : resolveDomain teU (.single (.union "U") []) = some ⟨0, .union "U", 4, 1⟩ := by decide
    have hResI : resolveDomain teU (.single (.union "U") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    have hFldI : lookupField teU "U" "i" = some (0, .int tInt) := by decide
    have hLkU : lookupTag teU "U" = some (TagDef.unionDef
        [("i", .int tInt), ("u", .int tUInt)] 4 4) := by decide
    have hNC : pathIsConst teU (.declared (.union "U")) [.field 0] = false := by decide
    have hncI : isCharacterType (.int tInt) = false := by decide
    have hEffOk : resolveEffSubobj teU (.union "U") [.field 0] 0 (.int tInt) = true := by decide
    have hEnc55 : encodeObj teU (.int tInt) (.specified (.int tInt 55)) = some bs55 :=
      encodeObj_int teU tInt 55 (by decide)
    have hLen55 : bs55.length = 4 := encodeInt_length tInt 55
    have hDec55 : decodeObj teU (.int tInt) bs55 = some (.specified (.int tInt 55)) := by
      rw [decodeObj_int]; exact decodeInt_encodeInt tInt 55 (by decide)
    have hRead55 : readBytesFromHeap m2.heap (.stack 1) 0 4 = some bs55 := by
      simpa [hLen55] using (readBytesFromHeap_writeBytesToHeap (h := m1.heap) (aid := .stack 1) (start := 0) (bs := bs55))
    have hCW : checkEffectiveWrite teU true m1 (.stack 1) am1 [.field 0] 0 (.int tInt) =
        .ok (.declared (.union "U")) := by
      simp [checkEffectiveWrite, m1, ext_get?_insert_self, hncI, hEffOk]
    have hCR : checkEffectiveRead teU true m2 (.stack 1) [.field 0] 0 (.int tInt) = .ok () := by
      simp [checkEffectiveRead, m2, m1, ext_get?_insert_self, hncI, hEffOk]
    have hreq1 : requireLive m1 (.stack 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
    have hreq2 : requireLive m2 (.stack 1) = .ok am1 := by simp [requireLive, m2, m1, ext_get?_insert_self]
    have hm1 : createStack teU MemState.empty (.union "U") = .ok (.stack 1, pu, m1) := by
      simp [createStack, initialDeclaredPtr, MemState.empty, hSzU, hAlU, pu, m1, am1]
    have hpi : memberShift teU m1 pu "U" "i" = .ok pi := by
      simp only [memberShift, hreq1, hResU, hLkU, List.findIdx?, List.findIdx?.go,
        SubobjDomain.elemPath, SubobjDomain.basePath, pu, pi, bind, Except.bind]
      simp
    have hm2 : storeObj teU true m1 pi (.int tInt) (.specified (.int tInt 55)) = .ok m2 := by
      have hNC' : pathIsConst teU am1.origin [.field 0] = false := hNC
      simp only [storeObj, hreq1, hResI, accessPathOf,
        hNC', hCW, hSzI, hAlI, hEnc55, hLen55, pi, bind, Except.bind]
      simp [m2, am1]
    change (do
      let (_, pu, m1) ← createStack teU MemState.empty (.union "U")
      let pi ← memberShift teU m1 pu "U" "i"
      let m2 ← storeObj teU true m1 pi (.int tInt) (.specified (.int tInt 55))
      loadObj teU true m2 pi (.int tInt)) = Except.ok (.specified (.int tInt 55))
    rw [hm1]; dsimp only [bind, Except.bind]
    rw [hpi]; dsimp only [bind, Except.bind]
    rw [hm2]; dsimp only [bind, Except.bind]
    simp only [loadObj, hreq2, hResI, accessPathOf,
      hCR, isNonCharScalar, hSzI, pi, bind, Except.bind]
    simp [hRead55, hDec55, am1]
  · let teF : TagEnv := [("F", computeStructLayout [] [("n", .int tInt), ("data", .array (.int tInt) none)])]
    let pf : PtrVal := .obj (.heap 1) (.single (.struct "F") []) 0
    let pd : PtrVal := .obj (.heap 1) (.fam (.struct "F") [.field 1] (.int tInt) 2) 0
    let p1 : PtrVal := .obj (.heap 1) (.fam (.struct "F") [.field 1] (.int tInt) 2) 1
    let am1 : AllocMeta := ⟨.allocated, .heap (some (.struct "F")), 12, 4, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 12 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.heap 1) am1
      life := ({} : AllocMapF Life).insert (.heap 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.heap 1) (.planned (.struct "F"))
      nextStack := 1, nextHeap := 2 }
    let bs88 := encodeInt tInt 88
    let m2 : MemState := { m1 with
      heap := writeBytesToHeap m1.heap (.heap 1) 8 bs88
      effective := m1.effective.insert (.heap 1) (.planned (.struct "F")) }
    have hSzF : sizeof teF (.struct "F") = 4 := by decide
    have hAlF : alignof teF (.struct "F") = 4 := by decide
    have hSzI : sizeof teF (.int tInt) = 4 := by decide
    have hAlI : alignof teF (.int tInt) = 4 := by decide
    have hResF : resolveDomain teF (.single (.struct "F") []) = some ⟨0, .struct "F", 4, 1⟩ := by decide
    have hResD : resolveDomain teF (.fam (.struct "F") [.field 1] (.int tInt) 2) = some ⟨4, .int tInt, 4, 2⟩ := by decide
    have hFldD : lookupField teF "F" "data" = some (4, .array (.int tInt) none) := by decide
    have hLkF : lookupTag teF "F" = some (TagDef.structDef
        [⟨"n", .int tInt, 0, false⟩] (some ("data", .int tInt, 4)) 4 4) := by decide
    have hNC : pathIsConst teF (.heap (some (.struct "F"))) [.field 1, .index 1] = false := by decide
    have hncI : isCharacterType (.int tInt) = false := by decide
    have hEffOk : resolveEffSubobj teF (.struct "F") [.field 1, .index 1] 8 (.int tInt) = true := by decide
    have hEnc88 : encodeObj teF (.int tInt) (.specified (.int tInt 88)) = some bs88 :=
      encodeObj_int teF tInt 88 (by decide)
    have hLen88 : bs88.length = 4 := encodeInt_length tInt 88
    have hDec88 : decodeObj teF (.int tInt) bs88 = some (.specified (.int tInt 88)) := by
      rw [decodeObj_int]; exact decodeInt_encodeInt tInt 88 (by decide)
    have hRead88 : readBytesFromHeap m2.heap (.heap 1) 8 4 = some bs88 := by
      simpa [hLen88] using (readBytesFromHeap_writeBytesToHeap (h := m1.heap) (aid := .heap 1) (start := 8) (bs := bs88))
    have hCW : checkEffectiveWrite teF true m1 (.heap 1) am1 [.field 1, .index 1] 8 (.int tInt) =
        .ok (.planned (.struct "F")) := by
      simp [checkEffectiveWrite, m1, ext_get?_insert_self, hncI, hEffOk]
    have hCR : checkEffectiveRead teF true m2 (.heap 1) [.field 1, .index 1] 8 (.int tInt) = .ok () := by
      simp [checkEffectiveRead, m2, m1, ext_get?_insert_self, hncI, hEffOk]
    have hreq1 : requireLive m1 (.heap 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
    have hreq2 : requireLive m2 (.heap 1) = .ok am1 := by simp [requireLive, m2, m1, ext_get?_insert_self]
    have hm1 : mallocHeap teF MemState.empty (some (.struct "F")) 12 4 = .ok (.heap 1, pf, m1) := by
      simp [mallocHeap, initialHeapPtr, MemState.empty, hSzF, hAlF, pf, m1, am1]
    have hpd : memberShift teF m1 pf "F" "data" = .ok pd := by
      simp only [memberShift, hreq1, hResF, hLkF, findFieldOrd, hSzI,
        SubobjDomain.elemPath, SubobjDomain.basePath, pf, pd, bind, Except.bind]
      simp [am1]
    have hp1 : arrayShift teF m1 pd 1 = .ok p1 := by
      simp only [arrayShift, hreq1, hResD, pd, p1, bind, Except.bind]
      simp
    have hm2 : storeObj teF true m1 p1 (.int tInt) (.specified (.int tInt 88)) = .ok m2 := by
      simp only [storeObj, hreq1, hResD, accessPathOf,
        hSzI, hAlI, hEnc88, hLen88, p1, bind, Except.bind]
      simp [am1, hNC, hCW, m2]
    change (do
      let (_, pf, m1) ← mallocHeap teF MemState.empty (some (.struct "F")) 12 4
      let pd ← memberShift teF m1 pf "F" "data"
      let p1 ← arrayShift teF m1 pd 1
      let m2 ← storeObj teF true m1 p1 (.int tInt) (.specified (.int tInt 88))
      loadObj teF true m2 p1 (.int tInt)) = Except.ok (.specified (.int tInt 88))
    rw [hm1]; dsimp only [bind, Except.bind]
    rw [hpd]; dsimp only [bind, Except.bind]
    rw [hp1]; dsimp only [bind, Except.bind]
    rw [hm2]; dsimp only [bind, Except.bind]
    simp only [loadObj, hreq2, hResD, accessPathOf,
      isNonCharScalar, hSzI, hAlI, p1, bind, Except.bind]
    simp [hCR, hRead88, hDec88, am1]

/-- `memcpy` enforces subobject bounds and rejects `NULL` even when `n == 0`. -/
theorem memcpy_bounds_and_null_zero :
    (memcpyBytes [] MemState.empty .null .null 0 = Except.error .invalidPointer) ∧
    ((do
      let (_, pm, m1) ← createStack [] MemState.empty (.array (.array (.int tInt) (some 1)) (some 2))
      let (_, px, m2) ← createStack [] m1 (.int tInt)
      let m3 ← storeObj [] true m2 px (.int tInt) (.specified (.int tInt 99))
      let rows ← arrayDecay [] m3 pm
      let row0 ← arrayDecay [] m3 rows
      let end0 ← arrayShift [] m3 row0 1
      memcpyBytes [] m3 end0 px 4) = Except.error .outOfBounds) := by
  constructor
  · rfl
  · let matTy := CType.array (.array (.int tInt) (some 1)) (some 2)
    let pm : PtrVal := .obj (.stack 1) (.single matTy []) 0
    let px : PtrVal := .obj (.stack 2) (.single (.int tInt) []) 0
    let rows : PtrVal := .obj (.stack 1) (.array matTy []) 0
    let row0 : PtrVal := .obj (.stack 1) (.array matTy [.index 0]) 0
    let end0 : PtrVal := .obj (.stack 1) (.array matTy [.index 0]) 1
    let am1 : AllocMeta := ⟨.automatic, .declared matTy, 8, 4, false⟩
    let am2 : AllocMeta := ⟨.automatic, .declared (.int tInt), 4, 4, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
      life := ({} : AllocMapF Life).insert (.stack 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared matTy)
      nextStack := 2, nextHeap := 1 }
    let m2 : MemState := {
      heap := writeBytesToHeap m1.heap (.stack 2) 0 (List.replicate 4 .unspec)
      info := m1.info.insert (.stack 2) am2
      life := m1.life.insert (.stack 2) .live
      effective := m1.effective.insert (.stack 2) (.declared (.int tInt))
      nextStack := 3, nextHeap := 1 }
    let bs99 := encodeInt tInt 99
    let m3 : MemState := { m2 with
      heap := writeBytesToHeap m2.heap (.stack 2) 0 bs99
      effective := m2.effective.insert (.stack 2) (.declared (.int tInt)) }
    have hSzM : sizeof [] matTy = 8 := by decide
    have hAlM : alignof [] matTy = 4 := by decide
    have hSzI : sizeof [] (.int tInt) = 4 := by decide
    have hAlI : alignof [] (.int tInt) = 4 := by decide
    have hResM : resolveDomain [] (.single matTy []) = some ⟨0, matTy, 8, 1⟩ := by decide
    have hResRows : resolveDomain [] (.array matTy []) = some ⟨0, .array (.int tInt) (some 1), 4, 2⟩ := by decide
    have hResR0 : resolveDomain [] (.array matTy [.index 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    have hResI : resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    have hEnc99 : encodeObj [] (.int tInt) (.specified (.int tInt 99)) = some bs99 :=
      encodeObj_int [] tInt 99 (by decide)
    have hLen99 : bs99.length = 4 := encodeInt_length tInt 99
    have hne12 : (AllocId.stack 2 : AllocId) ≠ .stack 1 := by decide
    have hncI : isCharacterType (.int tInt) = false := by decide
    have hEffOk : resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
    have hCW : checkEffectiveWrite [] true m2 (.stack 2) am2 [] 0 (.int tInt) =
        .ok (.declared (.int tInt)) := by
      simp [checkEffectiveWrite, m2, ext_get?_insert_self, hncI, hEffOk]
    have hreq2_2 : requireLive m2 (.stack 2) = .ok am2 := by simp [requireLive, m2, ext_get?_insert_self]
    have hreq3_1 : requireLive m3 (.stack 1) = .ok am1 := by
      have hL : m3.life.get? (.stack 1) = some .live := by
        show (((∅ : AllocMapF Life).insert (.stack 1) .live).insert (.stack 2) .live).get? (.stack 1) = some .live
        rw [ext_get?_insert_ne _ _ hne12, ext_get?_insert_self]
      have hI : m3.info.get? (.stack 1) = some am1 := by
        show (((∅ : AllocMapF AllocMeta).insert (.stack 1) am1).insert (.stack 2) am2).get? (.stack 1) = some am1
        rw [ext_get?_insert_ne _ _ hne12, ext_get?_insert_self]
      simp only [requireLive, ← Std.ExtTreeMap.get?_eq_getElem?, hL, hI]
    have hreq3_2 : requireLive m3 (.stack 2) = .ok am2 := by simp [requireLive, m3, m2, ext_get?_insert_self]
    have hm1 : createStack [] MemState.empty matTy = .ok (.stack 1, pm, m1) := by
      simp [createStack, initialDeclaredPtr, MemState.empty, hSzM, hAlM, pm, m1, am1]
    have hm2 : createStack [] m1 (.int tInt) = .ok (.stack 2, px, m2) := by
      simp [createStack, initialDeclaredPtr, hSzI, hAlI, m1, px, m2, am2]
    have hm3 : storeObj [] true m2 px (.int tInt) (.specified (.int tInt 99)) = .ok m3 := by
      simp only [storeObj, hreq2_2, hResI, accessPathOf,
        pathIsConst, pathIsConst.go, hCW, hSzI, hAlI, hEnc99, hLen99, px, bind, Except.bind]
      simp [m3, am2]
    have hrows : arrayDecay [] m3 pm = .ok rows := by
      simp only [arrayDecay, hreq3_1, hResM, SubobjDomain.elemPath, matTy, pm, rows, bind, Except.bind]
      simp
    have hrow0 : arrayDecay [] m3 rows = .ok row0 := by
      simp only [arrayDecay, hreq3_1, hResRows, SubobjDomain.elemPath, matTy, rows, row0, bind, Except.bind]
      simp
    have hend0 : arrayShift [] m3 row0 1 = .ok end0 := by
      simp only [arrayShift, hreq3_1, hResR0, row0, end0, bind, Except.bind]
      simp
    rw [hm1]; dsimp only [bind, Except.bind]
    rw [hm2]; dsimp only [bind, Except.bind]
    rw [hm3]; dsimp only [bind, Except.bind]
    rw [hrows]; dsimp only [bind, Except.bind]
    rw [hrow0]; dsimp only [bind, Except.bind]
    rw [hend0]; dsimp only [bind, Except.bind]
    simp only [memcpyBytes, memmoveBytes, ptrPhysOffset, hreq3_1, hreq3_2, hResR0, hResI,
      end0, px, bind, Except.bind]
    simp [am1, am2]

/-- `_Bool` rejects byte `2` as indeterminate, and char read of `ptrFrag` succeeds. -/
theorem bool_trap_and_ptrfrag_char_read :
    (decodeInt tBool [.byte 2] = none) ∧
    ((do
      let (_, ptgt, m1) ← createStack [] MemState.empty (.int tInt)
      let (_, pp, m2) ← createStack [] m1 (.ptr {} (.int tInt))
      let m3 ← storeObj [] true m2 pp (.ptr {} (.int tInt)) (.specified (.ptr ptgt))
      let pc ← convPtr [] m3 (.int tUChar) pp
      loadObj [] true m3 pc (.int tUChar)).isOk = true) := by
  constructor
  · rfl
  · let ptgt : PtrVal := .obj (.stack 1) (.single (.int tInt) []) 0
    let pp : PtrVal := .obj (.stack 2) (.single (.ptr {} (.int tInt)) []) 0
    let pc : PtrVal := .obj (.stack 2) (.repr (.ptr {} (.int tInt)) []) 0
    let am1 : AllocMeta := ⟨.automatic, .declared (.int tInt), 4, 4, false⟩
    let am2 : AllocMeta := ⟨.automatic, .declared (.ptr {} (.int tInt)), 8, 8, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 4 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
      life := ({} : AllocMapF Life).insert (.stack 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tInt))
      nextStack := 2, nextHeap := 1 }
    let m2 : MemState := {
      heap := writeBytesToHeap m1.heap (.stack 2) 0 (List.replicate 8 .unspec)
      info := m1.info.insert (.stack 2) am2
      life := m1.life.insert (.stack 2) .live
      effective := m1.effective.insert (.stack 2) (.declared (.ptr {} (.int tInt)))
      nextStack := 3, nextHeap := 1 }
    let bsP := encodePtr ptgt
    let m3 : MemState := { m2 with
      heap := writeBytesToHeap m2.heap (.stack 2) 0 bsP
      effective := m2.effective.insert (.stack 2) (.declared (.ptr {} (.int tInt))) }
    have hSzI : sizeof [] (.int tInt) = 4 := by decide
    have hAlI : alignof [] (.int tInt) = 4 := by decide
    have hSzP : sizeof [] (.ptr {} (.int tInt)) = 8 := by decide
    have hAlP : alignof [] (.ptr {} (.int tInt)) = 8 := by decide
    have hSzC : sizeof [] (.int tUChar) = 1 := by decide
    have hAlC : alignof [] (.int tUChar) = 1 := by decide
    have hResP : resolveDomain [] (.single (.ptr {} (.int tInt)) []) = some ⟨0, .ptr {} (.int tInt), 8, 1⟩ := by decide
    have hResC : resolveDomain [] (.repr (.ptr {} (.int tInt)) []) = some ⟨0, .int tUChar, 1, 8⟩ := by decide
    have hEncP : encodeObj [] (.ptr {} (.int tInt)) (.specified (.ptr ptgt)) = some bsP :=
      encodeObj_ptr [] {} (.int tInt) ptgt
    have hLenP : bsP.length = 8 := encodePtr_length ptgt
    have hncP : isCharacterType (.ptr {} (.int tInt)) = false := by decide
    have hchC : isCharacterType (.int tUChar) = true := by decide
    have hRead0 : readBytesFromHeap m3.heap (.stack 2) 0 1 = some [.ptrFrag ptgt 0] := by
      have hget : m3.heap.get? ⟨.stack 2, 0⟩ = some (some (.ptrFrag ptgt 0)) := by
        rw [show m3.heap = writeBytesToHeap m2.heap (.stack 2) 0 bsP from rfl,
            get?_writeBytesToHeap]
        rw [ite_eq_left ⟨rfl, by dsimp; omega, by dsimp; rw [hLenP]; omega⟩]
        simp [bsP, encodePtr]
      simp [readBytesFromHeap, ← Std.ExtTreeMap.get?_eq_getElem?, hget]
    have hEffOk : resolveEffSubobj [] (.ptr {} (.int tInt)) [] 0 (.ptr {} (.int tInt)) = true := by decide
    have hCW : checkEffectiveWrite [] true m2 (.stack 2) am2 [] 0 (.ptr {} (.int tInt)) =
        .ok (.declared (.ptr {} (.int tInt))) := by
      simp [checkEffectiveWrite, m2, ext_get?_insert_self, hncP, hEffOk]
    have hreq2 : requireLive m2 (.stack 2) = .ok am2 := by simp [requireLive, m2, ext_get?_insert_self]
    have hreq3 : requireLive m3 (.stack 2) = .ok am2 := by simp [requireLive, m3, m2, ext_get?_insert_self]
    have hm1 : createStack [] MemState.empty (.int tInt) = .ok (.stack 1, ptgt, m1) := by
      simp [createStack, initialDeclaredPtr, MemState.empty, hSzI, hAlI, ptgt, m1, am1]
    have hm2 : createStack [] m1 (.ptr {} (.int tInt)) = .ok (.stack 2, pp, m2) := by
      simp [createStack, initialDeclaredPtr, hSzP, hAlP, m1, pp, m2, am2]
    have hm3 : storeObj [] true m2 pp (.ptr {} (.int tInt)) (.specified (.ptr ptgt)) = .ok m3 := by
      simp only [storeObj, hreq2, hResP, accessPathOf,
        pathIsConst, pathIsConst.go, hCW, hSzP, hAlP, hEncP, hLenP, pp, bind, Except.bind]
      simp [m3, am2]
    have hpc : convPtr [] m3 (.int tUChar) pp = .ok pc := by
      simp only [convPtr, hreq3, hResP, SubobjDomain.elemPath, hchC, pp, pc, bind, Except.bind]
      simp
    rw [hm1]; dsimp only [bind, Except.bind]
    rw [hm2]; dsimp only [bind, Except.bind]
    rw [hm3]; dsimp only [bind, Except.bind]
    rw [hpc]; dsimp only [bind, Except.bind]
    simp only [loadObj, hreq3, hResC, accessPathOf, checkEffectiveRead, hchC,
      decodeObj, decodeObjAux, decodeInt, extractBytes, ptrFragByte,
      hSzC, hAlC, typeDepth, typeDepthAux, isNonCharScalar, hRead0, pc, bind, Except.bind]
    simp [am2, tUChar, sizeofInt, convInt, intMod]
    rfl

/-- Uninitialized non-char scalar read faults `.indeterminate`, and `const` member rejects write. -/
theorem uninit_scalar_and_const_member_fault :
    let teC : TagEnv := [("C", computeStructLayoutQ [] [("x", .int tInt, true), ("y", .int tInt, false)])]
    ((do
      let (_, px, m1) ← createStack [] MemState.empty (.int tInt)
      loadObj [] true m1 px (.int tInt)) = Except.error .indeterminate) ∧
    ((do
      let (_, pc, m1) ← createStack teC MemState.empty (.struct "C")
      let px ← memberShift teC m1 pc "C" "x"
      storeObj teC true m1 px (.int tInt) (.specified (.int tInt 7))) = Except.error .readOnly) := by
  constructor
  · let px : PtrVal := .obj (.stack 1) (.single (.int tInt) []) 0
    let am1 : AllocMeta := ⟨.automatic, .declared (.int tInt), 4, 4, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 4 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
      life := ({} : AllocMapF Life).insert (.stack 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tInt))
      nextStack := 2, nextHeap := 1 }
    have hSzI : sizeof [] (.int tInt) = 4 := by decide
    have hAlI : alignof [] (.int tInt) = 4 := by decide
    have hResI : resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    have hncI : isCharacterType (.int tInt) = false := by decide
    have hEffOk : resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
    have hCR : checkEffectiveRead [] true m1 (.stack 1) [] 0 (.int tInt) = .ok () := by
      simp [checkEffectiveRead, m1, ext_get?_insert_self, hncI, hEffOk]
    have hreq1 : requireLive m1 (.stack 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
    have hReadU : readBytesFromHeap m1.heap (.stack 1) 0 4 = some (List.replicate 4 .unspec) := by
      have h4 := readBytesFromHeap_writeBytesToHeap (h := {}) (aid := .stack 1) (start := 0) (bs := List.replicate 4 .unspec)
      simpa [m1] using h4
    have hm1 : createStack [] MemState.empty (.int tInt) = .ok (.stack 1, px, m1) := by
      simp [createStack, initialDeclaredPtr, MemState.empty, hSzI, hAlI, px, m1, am1]
    rw [hm1]; dsimp only [bind, Except.bind]
    simp only [loadObj, hreq1, hResI, accessPathOf, hCR, hSzI, hReadU,
      decodeObj, decodeObjAux, decodeInt, typeDepth, typeDepthAux,
      isNonCharScalar, px, bind, Except.bind]
    simp [am1, tInt, sizeofInt, isCharacterType,
      show extractBytes [MemByte.unspec, MemByte.unspec, MemByte.unspec, MemByte.unspec] = none by rfl]
  · let teC : TagEnv := [("C", computeStructLayoutQ [] [("x", .int tInt, true), ("y", .int tInt, false)])]
    let pc : PtrVal := .obj (.stack 1) (.single (.struct "C") []) 0
    let px : PtrVal := .obj (.stack 1) (.single (.struct "C") [.field 0]) 0
    let am1 : AllocMeta := ⟨.automatic, .declared (.struct "C"), 8, 4, false⟩
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
      info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
      life := ({} : AllocMapF Life).insert (.stack 1) .live
      effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.struct "C"))
      nextStack := 2, nextHeap := 1 }
    have hSzC : sizeof teC (.struct "C") = 8 := by decide
    have hAlC : alignof teC (.struct "C") = 4 := by decide
    have hResC : resolveDomain teC (.single (.struct "C") []) = some ⟨0, .struct "C", 8, 1⟩ := by decide
    have hLkC : lookupTag teC "C" = some (TagDef.structDef
        [⟨"x", .int tInt, 0, true⟩, ⟨"y", .int tInt, 4, false⟩] none 8 4) := by decide
    have hConst : pathIsConst teC am1.origin [.field 0] = true := by decide
    have hreq1 : requireLive m1 (.stack 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
    have hm1 : createStack teC MemState.empty (.struct "C") = .ok (.stack 1, pc, m1) := by
      simp [createStack, initialDeclaredPtr, MemState.empty, hSzC, hAlC, pc, m1, am1]
    have hpx : memberShift teC m1 pc "C" "x" = .ok px := by
      simp only [memberShift, hreq1, hResC, hLkC, findFieldOrd,
        SubobjDomain.elemPath, SubobjDomain.basePath, pc, px, bind, Except.bind]
      simp
    change (do
      let (_, pc, m1) ← createStack teC MemState.empty (.struct "C")
      let px ← memberShift teC m1 pc "C" "x"
      storeObj teC true m1 px (.int tInt) (.specified (.int tInt 7))) = Except.error .readOnly
    rw [hm1]; dsimp only [bind, Except.bind]
    rw [hpx]; dsimp only [bind, Except.bind]
    simp only [storeObj, hreq1, accessPathOf, hConst, px, bind, Except.bind]
    simp

/-- Unplanned `malloc(2 * sizeof(int))` supports array indexing after `(int *)` cast. -/
theorem raw_malloc_array_cast_works :
    (do
      let (_, raw, m1) ← mallocHeap [] MemState.empty none 8 8
      let p ← convPtr [] m1 (.int tInt) raw
      let p1 ← arrayShift [] m1 p 1
      pure p1) = Except.ok (.obj (.heap 1) (.array (.array (.int tInt) (some 2)) []) 1) := by
  let raw : PtrVal := .obj (.heap 1) (.raw 8) 0
  let p : PtrVal := .obj (.heap 1) (.array (.array (.int tInt) (some 2)) []) 0
  let p1 : PtrVal := .obj (.heap 1) (.array (.array (.int tInt) (some 2)) []) 1
  let am1 : AllocMeta := ⟨.allocated, .heap none, 8, 8, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) am1
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) .untyped
    nextStack := 1, nextHeap := 2 }
  have hSzI : sizeof [] (.int tInt) = 4 := by decide
  have hAlI : alignof [] (.int tInt) = 4 := by decide
  have hResP : resolveDomain [] (.array (.array (.int tInt) (some 2)) []) = some ⟨0, .int tInt, 4, 2⟩ := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hreq1 : requireLive m1 (.heap 1) = .ok am1 := by simp [requireLive, m1, ext_get?_insert_self]
  have hm1 : mallocHeap [] MemState.empty none 8 8 = .ok (.heap 1, raw, m1) := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, raw, m1, am1]
  have hp : convPtr [] m1 (.int tInt) raw = .ok p := by
    simp only [convPtr, hreq1, resolveDomain, hSzI, hAlI, hncI, raw, p, bind, Except.bind]
    simp [am1]
  have hp1 : arrayShift [] m1 p 1 = .ok p1 := by
    simp only [arrayShift, hreq1, hResP, p, p1, bind, Except.bind]
    simp
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [hp]; dsimp only [bind, Except.bind]
  rw [hp1]

/-- `memmoveBytes` / `memcpyBytes` copying a subobject into fresh `sizeof(int)` storage establishes `int`. -/
theorem memcpy_subobj_establishes_eff_type :
    (do
      let arrTy := CType.array (.int tInt) (some 2)
      let (_, pa, m1) ← createStack [] MemState.empty arrTy
      let a ← arrayDecay [] m1 pa
      let a1 ← arrayShift [] m1 a 1
      let m2 ← storeObj [] true m1 a1 (.int tInt) (.specified (.int tInt 33))
      let (dstAid, dst, m3) ← mallocHeap [] m2 none 4 4
      let m4 ← memcpyBytes [] m3 dst a1 4
      pure (m4.effective.get? dstAid)) = Except.ok (some (.established (.int tInt))) := by
  let arrTy := CType.array (.int tInt) (some 2)
  let pa : PtrVal := .obj (.stack 1) (.single arrTy []) 0
  let a : PtrVal := .obj (.stack 1) (.array arrTy []) 0
  let a1 : PtrVal := .obj (.stack 1) (.array arrTy []) 1
  let dst : PtrVal := .obj (.heap 1) (.raw 4) 0
  let amS : AllocMeta := ⟨.automatic, .declared arrTy, 8, 4, false⟩
  let amH : AllocMeta := ⟨.allocated, .heap none, 4, 4, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) amS
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared arrTy)
    nextStack := 2, nextHeap := 1 }
  let bs33 := encodeInt tInt 33
  let m2 : MemState := { m1 with
    heap := writeBytesToHeap m1.heap (.stack 1) 4 bs33
    effective := m1.effective.insert (.stack 1) (.declared arrTy) }
  let m3 : MemState := {
    heap := writeBytesToHeap m2.heap (.heap 1) 0 (List.replicate 4 .unspec)
    info := m2.info.insert (.heap 1) amH
    life := m2.life.insert (.heap 1) .live
    effective := m2.effective.insert (.heap 1) .untyped
    nextStack := 2, nextHeap := 2 }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.heap 1) 0 bs33
    effective := m3.effective.insert (.heap 1) (.established (.int tInt)) }
  have hne : (AllocId.heap 1 : AllocId) ≠ .stack 1 := by decide
  have hSzArr : sizeof [] arrTy = 8 := by decide
  have hAlArr : alignof [] arrTy = 4 := by decide
  have hSzI : sizeof [] (.int tInt) = 4 := by decide
  have hAlI : alignof [] (.int tInt) = 4 := by decide
  have hResS : resolveDomain [] (.single arrTy []) = some ⟨0, arrTy, 8, 1⟩ := by decide
  have hResA : resolveDomain [] (.array arrTy []) = some ⟨0, .int tInt, 4, 2⟩ := by decide
  have hResDst : resolveDomain [] (.raw 4) = some ⟨0, .int tUChar, 1, 4⟩ := by decide
  have hRP1 : resolvePath [] arrTy [.index 1] = some (4, .int tInt) := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hEffOk : resolveEffSubobj [] arrTy [.index 1] 4 (.int tInt) = true := by decide
  have hEnc33 : encodeObj [] (.int tInt) (.specified (.int tInt 33)) = some bs33 :=
    encodeObj_int [] tInt 33 (by decide)
  have hLen33 : bs33.length = 4 := encodeInt_length tInt 33
  have hCW : checkEffectiveWrite [] true m1 (.stack 1) amS [.index 1] 4 (.int tInt) =
      .ok (.declared arrTy) := by
    simp [checkEffectiveWrite, m1, ext_get?_insert_self, hncI, hEffOk]
  have hCE : copyEffFor [] m3 (.heap 1) (.stack 1) amH amS (.array arrTy []) 1 0 4 4 =
      some (.established (.int tInt)) := by
    simp [copyEffFor, m3, m2, m1, ← Std.ExtTreeMap.get?_eq_getElem?,
      ext_get?_insert_self, ext_get?_insert_ne _ _ hne,
      accessPathOf, SubobjDomain.elemPath, hRP1, hSzI, hAlI, amH, amS]
  have hRead33 : readBytesFromHeap m3.heap (.stack 1) 4 4 = some bs33 := by
    have h4 : readBytesFromHeap m3.heap (.stack 1) 4 bs33.length = some bs33 := by
      apply readBytesFromHeap_eq
      intro i hi
      rw [show m3.heap = writeBytesToHeap m2.heap (.heap 1) 0 (List.replicate 4 .unspec) from rfl,
          get?_writeBytesToHeap]
      rw [ite_eq_right (by intro h; exact (show (AllocId.stack 1 : AllocId) ≠ .heap 1 by decide) h.1)]
      rw [show m2.heap = writeBytesToHeap m1.heap (.stack 1) 4 bs33 from rfl,
          get?_writeBytesToHeap]
      rw [ite_eq_left ⟨rfl, by dsimp; omega, by dsimp; omega⟩]
      simp [hi]
    rwa [hLen33] at h4
  have hreq1 : requireLive m1 (.stack 1) = .ok amS := by simp [requireLive, m1, ext_get?_insert_self]
  have hreq3_h : requireLive m3 (.heap 1) = .ok amH := by simp [requireLive, m3, ext_get?_insert_self]
  have hreq3_s : requireLive m3 (.stack 1) = .ok amS := by
    have hL : m3.life.get? (.stack 1) = some .live := by
      show (((∅ : AllocMapF Life).insert (.stack 1) .live).insert (.heap 1) .live).get? (.stack 1) = some .live
      rw [ext_get?_insert_ne _ _ hne, ext_get?_insert_self]
    have hI : m3.info.get? (.stack 1) = some amS := by
      show (((∅ : AllocMapF AllocMeta).insert (.stack 1) amS).insert (.heap 1) amH).get? (.stack 1) = some amS
      rw [ext_get?_insert_ne _ _ hne, ext_get?_insert_self]
    simp only [requireLive, ← Std.ExtTreeMap.get?_eq_getElem?, hL, hI]
  have hm1 : createStack [] MemState.empty arrTy = .ok (.stack 1, pa, m1) := by
    simp [createStack, initialDeclaredPtr, MemState.empty, hSzArr, hAlArr, pa, m1, amS]
  have ha : arrayDecay [] m1 pa = .ok a := by
    simp only [arrayDecay, hreq1, hResS, SubobjDomain.elemPath, arrTy, pa, a, bind, Except.bind]
    simp
  have ha1 : arrayShift [] m1 a 1 = .ok a1 := by
    simp only [arrayShift, hreq1, hResA, a, a1, bind, Except.bind]
    simp
  have hm2 : storeObj [] true m1 a1 (.int tInt) (.specified (.int tInt 33)) = .ok m2 := by
    have hNC' : pathIsConst [] (.declared arrTy) [.index 1] = false := by decide
    simp only [storeObj, hreq1, hResA, accessPathOf,
      hSzI, hAlI, hEnc33, hLen33, a1, bind, Except.bind]
    simp [amS, hNC', hCW, m2]
  have hm3 : mallocHeap [] m2 none 4 4 = .ok (.heap 1, dst, m3) := by
    simp [mallocHeap, initialHeapPtr, m2, m1, dst, m3, amH]
  have hm4 : memcpyBytes [] m3 dst a1 4 = .ok m4 := by
    simp only [memcpyBytes, memmoveBytes, ptrPhysOffset, hreq3_h, hreq3_s, hResDst, hResA,
      hRead33, hCE, dst, a1, bind, Except.bind]
    simp [m4, amH, amS]
  dsimp only
  rw [hm1]; dsimp only [bind, Except.bind]
  rw [ha]; dsimp only [bind, Except.bind]
  rw [ha1]; dsimp only [bind, Except.bind]
  rw [hm2]; dsimp only [bind, Except.bind]
  rw [hm3]; dsimp only [bind, Except.bind]
  rw [hm4]; dsimp only [bind, Except.bind]
  simp [m4, ext_get?_insert_self, pure, Except.pure]

/-- `mallocHeap` rejects 0-size plans such as `some .void`. -/
theorem malloc_void_plan_rejected :
    mallocHeap [] MemState.empty (some .void) 4 4 = Except.error .malformedCore := by
  rfl

#print axioms struct_ordinal_aliasing_rejected
#print axioms char_roundtrip_restores_array_domain
#print axioms struct_first_member_roundtrip
#print axioms union_and_fam_work
#print axioms memcpy_bounds_and_null_zero
#print axioms bool_trap_and_ptrfrag_char_read
#print axioms uninit_scalar_and_const_member_fault
#print axioms raw_malloc_array_cast_works
#print axioms memcpy_subobj_establishes_eff_type
#print axioms malloc_void_plan_rejected

end C11.Tests
