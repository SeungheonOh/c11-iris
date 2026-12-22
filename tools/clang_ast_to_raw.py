#!/usr/bin/env python3
"""Convert Clang JSON AST (`clang -std=c11 -target x86_64-linux-gnu -fsyntax-only -Xclang -ast-dump=json`)
into c11-iris schema-2 normalized RawTU JSON.

Usage:
    clang -std=c11 -target x86_64-linux-gnu -fsyntax-only -Xclang -ast-dump=json input.c \\
      | python3 tools/clang_ast_to_raw.py [-o input.raw.json]
"""

from __future__ import annotations
import argparse
import json
import re
import struct
import sys
from typing import Any, Dict, List, Optional, Tuple


INT_TYPE_MAP: Dict[str, Tuple[str, str, bool]] = {
    "_Bool": ("unsigned", "bool", False),
    "bool": ("unsigned", "bool", False),
    "char": ("signed", "char", True),
    "signed char": ("signed", "char", False),
    "unsigned char": ("unsigned", "char", False),
    "short": ("signed", "short", False),
    "short int": ("signed", "short", False),
    "signed short": ("signed", "short", False),
    "signed short int": ("signed", "short", False),
    "unsigned short": ("unsigned", "short", False),
    "unsigned short int": ("unsigned", "short", False),
    "int": ("signed", "int", False),
    "signed": ("signed", "int", False),
    "signed int": ("signed", "int", False),
    "unsigned": ("unsigned", "int", False),
    "unsigned int": ("unsigned", "int", False),
    "long": ("signed", "long", False),
    "long int": ("signed", "long", False),
    "signed long": ("signed", "long", False),
    "signed long int": ("signed", "long", False),
    "unsigned long": ("unsigned", "long", False),
    "unsigned long int": ("unsigned", "long", False),
    "long long": ("signed", "longLong", False),
    "long long int": ("signed", "longLong", False),
    "signed long long": ("signed", "longLong", False),
    "signed long long int": ("signed", "longLong", False),
    "unsigned long long": ("unsigned", "longLong", False),
    "unsigned long long int": ("unsigned", "longLong", False),
}

INT_SIZES: Dict[str, int] = {
    "bool": 1,
    "char": 1,
    "short": 2,
    "int": 4,
    "long": 8,
    "longLong": 8,
}

STRUCT_PACK_FMTS: Dict[Tuple[str, int], str] = {
    ("unsigned", 1): "<B",
    ("signed", 1): "<b",
    ("unsigned", 2): "<H",
    ("signed", 2): "<h",
    ("unsigned", 4): "<I",
    ("signed", 4): "<i",
    ("unsigned", 8): "<Q",
    ("signed", 8): "<q",
}


def mk_int_type(signedness: str, rank: str, is_plain_char: bool = False) -> Dict[str, Any]:
    return {"signedness": signedness, "rank": rank, "isPlainChar": is_plain_char}


SIZE_T_TY: Dict[str, Any] = {"kind": "int", "intType": mk_int_type("unsigned", "long", False)}
PTRDIFF_T_TY: Dict[str, Any] = {"kind": "int", "intType": mk_int_type("signed", "long", False)}
INT_TY: Dict[str, Any] = {"kind": "int", "intType": mk_int_type("signed", "int", False)}


def _strip_leading_quals(q: str) -> Tuple[str, bool, bool, bool]:
    is_const = False
    is_volatile = False
    is_restrict = False
    s = q.strip()
    while True:
        if s.startswith("const "):
            is_const = True
            s = s[6:].strip()
        elif s.startswith("volatile "):
            is_volatile = True
            s = s[9:].strip()
        elif s.startswith("restrict "):
            is_restrict = True
            s = s[9:].strip()
        elif s.startswith("_Atomic "):
            s = s[8:].strip()
        else:
            break
    return s, is_const, is_volatile, is_restrict


def _strip_trailing_quals(q: str) -> Tuple[str, bool, bool, bool]:
    is_const = False
    is_volatile = False
    is_restrict = False
    s = q.strip()
    while True:
        matched = False
        for kw, idx in (("const", 0), ("volatile", 1), ("restrict", 2)):
            if s.endswith(" " + kw) or s.endswith("*" + kw) or s.endswith(")" + kw):
                if idx == 0:
                    is_const = True
                elif idx == 1:
                    is_volatile = True
                else:
                    is_restrict = True
                s = s[: -len(kw)].strip()
                matched = True
                break
        if not matched:
            break
    return s, is_const, is_volatile, is_restrict


def _split_top_level_commas(s: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(s):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(s[start:i].strip())
            start = i + 1
    tail = s[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def _parse_type_str(
    qtype: str,
    typedefs: Optional[Dict[str, Tuple[Dict[str, Any], bool]]] = None,
) -> Tuple[Dict[str, Any], bool]:
    q = qtype.strip()
    # Unwrap outer parentheses if they match the entire string.
    while q.startswith("(") and q.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(q):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(q) - 1:
                    wraps = False
                    break
        if wraps:
            q = q[1:-1].strip()
        else:
            break

    # Function pointer: `ret (*)(params)` or `ret (* const)(params)`
    m_fnptr = re.match(r"^(.*?)\(\s*\*(.*?)\)\s*\((.*)\)\s*$", q)
    if m_fnptr:
        ret_s, ptr_quals_s, params_s = m_fnptr.group(1), m_fnptr.group(2), m_fnptr.group(3)
        ret_ty, _ = _parse_type_str(ret_s, typedefs)
        _, pc, pv, pr = _strip_leading_quals(ptr_quals_s)
        variadic = False
        param_tys: List[Dict[str, Any]] = []
        ps = params_s.strip()
        if ps and ps != "void":
            for p in _split_top_level_commas(ps):
                if p == "...":
                    variadic = True
                else:
                    pt, _ = _parse_type_str(p, typedefs)
                    param_tys.append(pt)
        fn_ty = {"kind": "fn", "ret": ret_ty, "params": param_tys, "variadic": variadic}
        return (
            {
                "kind": "ptr",
                "qual": {"const": pc, "volatile": pv, "restrict": pr},
                "pointee": fn_ty,
            },
            pc,
        )

    # Function type: `ret (params)`
    m_fn = re.match(r"^([^(]+?)\(([^()]*)\)\s*$", q)
    if m_fn and not q.endswith("]"):
        ret_s, params_s = m_fn.group(1).strip(), m_fn.group(2).strip()
        ret_ty, _ = _parse_type_str(ret_s, typedefs)
        variadic = False
        param_tys = []
        if params_s and params_s != "void":
            for p in _split_top_level_commas(params_s):
                if p == "...":
                    variadic = True
                else:
                    pt, _ = _parse_type_str(p, typedefs)
                    param_tys.append(pt)
        return {"kind": "fn", "ret": ret_ty, "params": param_tys, "variadic": variadic}, False

    # Trailing qualifiers (e.g., `int *const`, `struct S const`)
    q_no_trail, tc, tv, tr = _strip_trailing_quals(q)

    # Pointer: split at top-level trailing `*` (so `const int *` vs `int *const` stays exact)
    depth = 0
    star_pos = -1
    for i, ch in enumerate(q_no_trail):
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        elif ch == "*" and depth == 0:
            star_pos = i
    if star_pos != -1 and star_pos == len(q_no_trail) - 1:
        pointee_s = q_no_trail[:star_pos].strip()
        pointee_ty, _ = _parse_type_str(pointee_s, typedefs)
        return (
            {
                "kind": "ptr",
                "qual": {"const": False, "volatile": False, "restrict": False},
                "pointee": pointee_ty,
            },
            tc,
        )

    # Array: handle multi-dimensional arrays `T[N][M]` left-to-right!
    # Check array BEFORE `struct ` / `union ` so `struct S[2]` parses as array of struct S.
    if q_no_trail.endswith("]") and "[" in q_no_trail:
        # Peel outermost array bound at the RIGHT (`[M]`), then recurse on `T[N]` -> wait:
        # In C, `int a[2][3]` is an array of 2 elements, each `int[3]`.
        # So the FIRST `[2]` is the OUTER dimension!
        first_lb = q_no_trail.find("[")
        elem_base = q_no_trail[:first_lb].strip()
        dims_str = q_no_trail[first_lb:]
        # Make sure the brackets are balanced trailing dimensions.
        dims: List[Optional[int]] = []
        pos = 0
        ok_dims = True
        while pos < len(dims_str):
            if dims_str[pos] != "[":
                ok_dims = False
                break
            rb = dims_str.find("]", pos + 1)
            if rb == -1:
                ok_dims = False
                break
            nstr = dims_str[pos + 1 : rb].strip()
            if nstr == "":
                dims.append(None)
            elif nstr.isdigit():
                dims.append(int(nstr))
            else:
                raise ValueError(f"Unsupported non-constant array bound in type: {qtype!r}")
            pos = rb + 1
        if ok_dims and dims:
            elem_ty, elem_const = _parse_type_str(elem_base, typedefs)
            cur = elem_ty
            for n in reversed(dims):
                cur = {"kind": "array", "elem": cur, "len": n}
            return cur, (tc or elem_const)

    # Strip leading qualifiers for non-pointer, non-array scalar/record types.
    q_core, lc, _lv, _lr = _strip_leading_quals(q_no_trail)
    is_const = tc or lc
    if q_core == "void":
        return {"kind": "void"}, is_const
    if q_core.startswith("struct "):
        return {"kind": "struct", "tag": q_core[7:].strip()}, is_const
    if q_core.startswith("union "):
        return {"kind": "union", "tag": q_core[6:].strip()}, is_const
    if q_core in INT_TYPE_MAP:
        s, r, pc = INT_TYPE_MAP[q_core]
        return {"kind": "int", "intType": mk_int_type(s, r, pc)}, is_const
    if typedefs and q_core in typedefs:
        td_ty, td_const = typedefs[q_core]
        return td_ty, (is_const or td_const)
    raise ValueError(f"Unsupported C type in converter: {qtype!r}")


def parse_qual_type(
    type_obj_or_str: Any,
    typedefs: Optional[Dict[str, Tuple[Dict[str, Any], bool]]] = None,
) -> Tuple[Dict[str, Any], bool]:
    """Parse a Clang type dict (preferring `desugaredQualType`) or raw type string.
    Returns `(raw_type_json, is_outer_const)`."""
    if isinstance(type_obj_or_str, dict):
        qt = type_obj_or_str.get("desugaredQualType") or type_obj_or_str.get("qualType", "")
    else:
        qt = str(type_obj_or_str)
    return _parse_type_str(qt, typedefs)


def _loc_file(loc: Any) -> Optional[str]:
    if not isinstance(loc, dict):
        return None
    f = loc.get("file")
    if isinstance(f, str) and f:
        return f
    for key in ("expansionLoc", "spellingLoc"):
        sub = loc.get(key)
        if isinstance(sub, dict):
            sf = sub.get("file")
            if isinstance(sf, str) and sf:
                return sf
    return None


def _is_system_file(path: str) -> bool:
    return (
        path.startswith("/usr/include/")
        or path.startswith("/usr/lib/")
        or path.startswith("/nix/store/")
        or "/include/clang/" in path
    )


def _find_record_decl_id(node: Dict[str, Any]) -> Optional[str]:
    kind = node.get("kind")
    if kind == "RecordType":
        decl = node.get("decl")
        if isinstance(decl, dict) and decl.get("kind") == "RecordDecl" and isinstance(decl.get("id"), str):
            return decl["id"]
    for c in node.get("inner", []):
        if isinstance(c, dict):
            rid = _find_record_decl_id(c)
            if rid is not None:
                return rid
    return None


def is_ptr_or_array_type(ty: Dict[str, Any]) -> bool:
    return ty["kind"] in ("ptr", "array")


def is_int_type(ty: Dict[str, Any]) -> bool:
    return ty["kind"] == "int"


def align_up(off: int, align: int) -> int:
    a = max(1, align)
    rem = off % a
    return off if rem == 0 else off + (a - rem)


class Converter:
    def __init__(self) -> None:
        self.tags: List[Dict[str, Any]] = []
        self.tag_map: Dict[str, Dict[str, Any]] = {}
        self.globals: List[Dict[str, Any]] = []
        self.global_by_name: Dict[str, int] = {}
        self.global_types: Dict[str, Dict[str, Any]] = {}
        self.global_id_map: Dict[str, str] = {}  # clang DeclId -> global name (incl. lifted statics)
        self.funs: List[Dict[str, Any]] = []
        self.typedefs: Dict[str, Tuple[Dict[str, Any], bool]] = {}
        self.anon_records: Dict[str, Dict[str, Any]] = {}
        self.decl_ids: Dict[str, int] = {}
        self.next_decl = 1
        self.next_scope = 1
        self.label_names: Dict[str, str] = {}
        self.cur_fn_name: str = ""

    def parse_qual_type(self, type_obj_or_str: Any) -> Tuple[Dict[str, Any], bool]:
        return parse_qual_type(type_obj_or_str, self.typedefs)

    def get_decl_id(self, clang_id: str) -> int:
        if clang_id not in self.decl_ids:
            self.decl_ids[clang_id] = self.next_decl
            self.next_decl += 1
        return self.decl_ids[clang_id]

    def sizeof_ty(self, ty: Dict[str, Any]) -> int:
        k = ty["kind"]
        if k == "int":
            return INT_SIZES[ty["intType"]["rank"]]
        if k == "ptr":
            return 8
        if k == "array":
            if ty["len"] is None:
                return 0
            return ty["len"] * self.sizeof_ty(ty["elem"])
        if k in ("struct", "union"):
            td = self.tag_map.get(ty["tag"])
            if td is None:
                raise ValueError(f"sizeof on unknown tag {ty['tag']!r}")
            return td["_size"]
        return 0

    def alignof_ty(self, ty: Dict[str, Any]) -> int:
        k = ty["kind"]
        if k == "int":
            return INT_SIZES[ty["intType"]["rank"]]
        if k == "ptr":
            return 8
        if k == "array":
            return self.alignof_ty(ty["elem"])
        if k in ("struct", "union"):
            td = self.tag_map.get(ty["tag"])
            if td is None:
                raise ValueError(f"alignof on unknown tag {ty['tag']!r}")
            return td["_align"]
        return 1

    def convert_tu(self, node: Dict[str, Any]) -> Dict[str, Any]:
        current_file = ""
        for child in node.get("inner", []):
            lf = _loc_file(child.get("loc"))
            if lf is not None:
                current_file = lf
            if child.get("isImplicit"):
                continue
            kind = child.get("kind")
            if _is_system_file(current_file):
                if kind == "TypedefDecl":
                    self._record_typedef(child, allow_anon=False)
                continue
            if kind == "RecordDecl" and child.get("completeDefinition"):
                rname = child.get("name", "")
                if rname:
                    self.convert_record(child)
                elif isinstance(child.get("id"), str):
                    self.anon_records[child["id"]] = child
            elif kind == "TypedefDecl":
                self._record_typedef(child, allow_anon=True)
            elif kind == "VarDecl":
                self.convert_global(child)
            elif kind == "FunctionDecl" and any(c.get("kind") == "CompoundStmt" for c in child.get("inner", [])):
                self.convert_fun(child)
        clean_tags = [
            {"id": t["id"], "name": t["name"], "isUnion": t["isUnion"], "fields": t["fields"]}
            for t in self.tags
        ]
        return {
            "schema": 2,
            "target": "x86_64-linux-gnu",
            "tags": clean_tags,
            "globals": self.globals,
            "funs": self.funs,
        }

    def _record_typedef(self, node: Dict[str, Any], allow_anon: bool) -> None:
        tname = node.get("name", "")
        if not tname:
            return
        if allow_anon:
            rec_id = _find_record_decl_id(node)
            if rec_id is not None and rec_id in self.anon_records:
                rec_node = self.anon_records.pop(rec_id)
                self.convert_record(rec_node, override_name=tname)
                tag_kind = "union" if rec_node.get("tagUsed") == "union" else "struct"
                self.typedefs[tname] = ({"kind": tag_kind, "tag": tname}, False)
                return
        try:
            ty, is_const = self.parse_qual_type(node["type"])
            self.typedefs[tname] = (ty, is_const)
        except ValueError:
            pass

    def convert_record(self, node: Dict[str, Any], override_name: Optional[str] = None) -> None:
        name = override_name or node.get("name", "")
        if not name:
            return
        is_union = node.get("tagUsed") == "union"
        fields: List[Dict[str, Any]] = []
        off = 0
        max_align = 1
        max_size = 0
        for c in node.get("inner", []):
            if c.get("kind") == "FieldDecl":
                if c.get("isBitfield") or "bitWidth" in c:
                    raise ValueError(f"Bitfields are not supported: {name}.{c.get('name', '')}")
                fty, fconst = self.parse_qual_type(c["type"])
                fields.append({
                    "name": c["name"],
                    "ty": fty,
                    "isConst": fconst,
                })
                fsz = self.sizeof_ty(fty)
                fal = max(1, self.alignof_ty(fty))
                max_align = max(max_align, fal)
                if is_union:
                    max_size = max(max_size, fsz)
                else:
                    if fty["kind"] == "array" and fty["len"] is None:
                        off = align_up(off, fal)
                    else:
                        off = align_up(off, fal) + fsz
        total_size = align_up(max_size if is_union else off, max_align)
        td = {
            "id": len(self.tags),
            "name": name,
            "isUnion": is_union,
            "fields": fields,
            "_size": total_size,
            "_align": max_align,
        }
        self.tags.append(td)
        self.tag_map[name] = td

    def _eval_const_int(self, node: Dict[str, Any]) -> Optional[int]:
        kind = node.get("kind")
        if kind == "ParenExpr":
            return self._eval_const_int(node["inner"][0])
        if kind == "IntegerLiteral":
            return int(str(node["value"]))
        if kind == "ImplicitCastExpr" or kind == "CStyleCastExpr":
            return self._eval_const_int(node["inner"][0])
        if kind == "UnaryOperator":
            v = self._eval_const_int(node["inner"][0])
            if v is None:
                return None
            op = node["opcode"]
            if op == "-":
                return -v
            if op == "+":
                return v
            if op == "~":
                return ~v
        if kind == "BinaryOperator":
            l = self._eval_const_int(node["inner"][0])
            r = self._eval_const_int(node["inner"][1])
            if l is None or r is None:
                return None
            op = node["opcode"]
            if op == "+":
                return l + r
            if op == "-":
                return l - r
            if op == "*":
                return l * r
            if op == "/" and r != 0:
                return int(l / r)
            if op == "%" and r != 0:
                return l % r
            if op == "<<":
                return l << r
            if op == ">>":
                return l >> r
            if op == "&":
                return l & r
            if op == "|":
                return l | r
            if op == "^":
                return l ^ r
        if kind == "UnaryExprOrTypeTraitExpr" and node.get("name") == "sizeof":
            return self._eval_sizeof(node)
        return None

    def _encode_const_init(self, ty: Dict[str, Any], init_node: Optional[Dict[str, Any]]) -> List[int]:
        sz = self.sizeof_ty(ty)
        if init_node is None:
            return []
        if ty["kind"] == "int":
            val = self._eval_const_int(init_node)
            if val is None:
                raise ValueError(f"Non-constant global/static int initializer: {init_node.get('kind')!r}")
            it = ty["intType"]
            width = INT_SIZES[it["rank"]]
            fmt = STRUCT_PACK_FMTS[(it["signedness"], width)]
            if it["signedness"] == "unsigned":
                val = val % (1 << (8 * width))
            return list(struct.pack(fmt, val))
        if ty["kind"] == "array" and ty["len"] is not None:
            out: List[int] = []
            if init_node.get("kind") == "InitListExpr":
                elems = init_node.get("inner", [])
                esz = self.sizeof_ty(ty["elem"])
                for i in range(ty["len"]):
                    if i < len(elems):
                        out.extend(self._encode_const_init(ty["elem"], elems[i]))
                    else:
                        out.extend([0] * esz)
                return out
            raise ValueError(f"Unsupported global/static array initializer: {init_node.get('kind')!r}")
        if ty["kind"] == "ptr":
            if init_node.get("kind") in ("ImplicitCastExpr", "CStyleCastExpr"):
                if init_node.get("castKind") == "NullToPointer":
                    return [0] * 8
                v = self._eval_const_int(init_node["inner"][0])
                if v == 0:
                    return [0] * 8
            raise ValueError(f"Unsupported non-null constant pointer initializer: {init_node.get('kind')!r}")
        raise ValueError(f"Unsupported constant initializer for type {ty!r}")

    def _register_global(self, name: str, ty: Dict[str, Any], is_const: bool, init_bytes: List[int], clang_id: str) -> None:
        if clang_id:
            self.global_id_map[clang_id] = name
        if name in self.global_by_name:
            idx = self.global_by_name[name]
            existing = self.globals[idx]
            # Prefer definition with initializer over tentative definition.
            if init_bytes and not existing["initBytes"]:
                existing["initBytes"] = init_bytes
                existing["readOnly"] = existing["readOnly"] or is_const
            elif not existing["readOnly"] and is_const:
                existing["readOnly"] = True
            return
        idx = len(self.globals)
        self.global_by_name[name] = idx
        self.global_types[name] = ty
        self.globals.append({
            "id": idx,
            "name": name,
            "ty": ty,
            "readOnly": is_const,
            "initBytes": init_bytes,
        })

    def convert_global(self, node: Dict[str, Any]) -> None:
        if node.get("storageClass") == "extern" and not node.get("inner"):
            return
        name = node["name"]
        ty, is_const = self.parse_qual_type(node["type"])
        init_node = node["inner"][0] if node.get("inner") else None
        init_bytes = self._encode_const_init(ty, init_node) if init_node is not None else []
        self._register_global(name, ty, is_const, init_bytes, node.get("id", ""))

    def _collect_labels(self, node: Dict[str, Any]) -> None:
        if not isinstance(node, dict):
            return
        if node.get("kind") == "LabelStmt" and "name" in node and "id" in node:
            self.label_names[node["id"]] = node["name"]
            if "declId" in node:
                self.label_names[node["declId"]] = node["name"]
        for c in node.get("inner", []):
            self._collect_labels(c)

    def convert_fun(self, node: Dict[str, Any]) -> None:
        self.cur_fn_name = node["name"]
        self.label_names = {}
        params = []
        body = None
        for c in node.get("inner", []):
            if c.get("kind") == "CompoundStmt":
                self._collect_labels(c)
        for c in node.get("inner", []):
            if c.get("kind") == "ParmVarDecl":
                pty, pconst = self.parse_qual_type(c["type"])
                params.append({
                    "declId": self.get_decl_id(c["id"]),
                    "name": c.get("name", ""),
                    "ty": pty,
                    "isConst": pconst,
                })
            elif c.get("kind") == "CompoundStmt":
                body = self.convert_stmt(c)
        fn_qt = node["type"].get("desugaredQualType") or node["type"]["qualType"]
        ret_qt = fn_qt.split("(", 1)[0].strip()
        ret_ty, _ = self.parse_qual_type(ret_qt)
        self.funs.append({
            "id": len(self.funs),
            "name": node["name"],
            "retTy": ret_ty,
            "params": params,
            "body": body,
        })

    def _eval_sizeof(self, node: Dict[str, Any]) -> int:
        if "argType" in node:
            ty, _ = self.parse_qual_type(node["argType"])
            return self.sizeof_ty(ty)
        if node.get("inner"):
            ty, _ = self.parse_qual_type(node["inner"][0]["type"])
            return self.sizeof_ty(ty)
        raise ValueError("sizeof node missing argType and operand")

    def _attach_malloc_plan(self, inner: Dict[str, Any], dst_ptr_ty: Dict[str, Any]) -> Dict[str, Any]:
        if inner.get("k") != "malloc" or inner.get("plan") is not None:
            return inner
        if dst_ptr_ty.get("kind") != "ptr":
            return inner
        pt = dst_ptr_ty["pointee"]
        if pt.get("kind") == "void":
            return inner
        if pt.get("kind") == "array" and pt.get("len") is None:
            return inner
        try:
            esz = self.sizeof_ty(pt)
        except Exception:
            return inner
        if esz > 0 and inner.get("sz") == esz:
            return {**inner, "plan": pt}
        return inner

    def _mk_zero(self, ty: Dict[str, Any]) -> Dict[str, Any]:
        return {"k": "intLit", "ty": ty["intType"], "v": "0"}

    def _mk_to_bool(self, expr_node: Dict[str, Any]) -> Dict[str, Any]:
        ty, _ = self.parse_qual_type(expr_node["type"])
        e = self.convert_expr(expr_node)
        if is_ptr_or_array_type(ty):
            pt = ty["pointee"] if ty["kind"] == "ptr" else ty["elem"]
            return {"k": "ptrCmp", "op": "ne", "e1": e, "e2": {"k": "nullLit", "pt": pt}}
        if is_int_type(ty):
            return {"k": "binOp", "op": "ne", "ty": ty["intType"], "e1": e, "e2": self._mk_zero(ty)}
        return e

    def convert_expr(self, node: Dict[str, Any], discard_val: bool = False) -> Dict[str, Any]:
        kind = node.get("kind")
        if kind == "ParenExpr":
            return self.convert_expr(node["inner"][0], discard_val=discard_val)
        if kind == "IntegerLiteral":
            t, _ = self.parse_qual_type(node["type"])
            return {"k": "intLit", "ty": t["intType"], "v": str(node["value"])}
        if kind == "CharacterLiteral":
            t, _ = self.parse_qual_type(node["type"])
            return {"k": "intLit", "ty": t["intType"], "v": str(node["value"])}
        if kind == "UnaryExprOrTypeTraitExpr":
            if node.get("name") == "sizeof":
                sz = self._eval_sizeof(node)
                return {"k": "intLit", "ty": SIZE_T_TY["intType"], "v": str(sz)}
            raise ValueError(f"Unsupported type trait expr: {node.get('name')!r}")
        if kind == "DeclRefExpr":
            ref = node["referencedDecl"]
            if ref["kind"] == "FunctionDecl":
                return {"k": "funRef", "name": ref["name"]}
            ref_id = ref.get("id", "")
            if ref_id in self.global_id_map:
                gname = self.global_id_map[ref_id]
                return {"k": "globalAddr", "name": gname, "ty": self.global_types[gname]}
            if ref["name"] in self.global_types and ref_id not in self.decl_ids:
                gname = ref["name"]
                return {"k": "globalAddr", "name": gname, "ty": self.global_types[gname]}
            did = self.get_decl_id(ref_id)
            return {"k": "varAddr", "decl": did}
        if kind == "ImplicitCastExpr":
            ck = node.get("castKind")
            src_node = node["inner"][0]
            dst, _ = self.parse_qual_type(node["type"])
            if ck == "NullToPointer":
                pt = dst["pointee"] if dst["kind"] == "ptr" else {"kind": "void"}
                return {"k": "nullLit", "pt": pt}
            if ck == "PointerToBoolean":
                inner = self.convert_expr(src_node)
                src_ty, _ = self.parse_qual_type(src_node["type"])
                pt = src_ty["pointee"] if src_ty["kind"] == "ptr" else {"kind": "void"}
                return {"k": "ptrCmp", "op": "ne", "e1": inner, "e2": {"k": "nullLit", "pt": pt}}
            if ck == "IntegralToBoolean":
                inner = self.convert_expr(src_node)
                src_ty, _ = self.parse_qual_type(src_node["type"])
                return {"k": "binOp", "op": "ne", "ty": src_ty["intType"], "e1": inner, "e2": self._mk_zero(src_ty)}
            if ck == "FunctionToPointerDecay":
                return self.convert_expr(src_node)
            inner = self.convert_expr(src_node)
            if ck == "LValueToRValue":
                return {"k": "load", "ty": dst, "addr": inner}
            if ck == "ArrayToPointerDecay":
                return {"k": "arrayDecay", "e": inner}
            if ck == "IntegralCast" and dst["kind"] == "int":
                return {"k": "castInt", "dst": dst["intType"], "e": inner}
            if ck == "BitCast" and dst["kind"] == "ptr":
                inner = self._attach_malloc_plan(inner, dst)
                return {"k": "castPtr", "dst": dst["pointee"], "e": inner}
            if ck == "NoOp":
                return inner
            return inner
        if kind == "CStyleCastExpr":
            ck = node.get("castKind")
            src_node = node["inner"][0]
            dst, _ = self.parse_qual_type(node["type"])
            if ck == "NullToPointer":
                pt = dst["pointee"] if dst["kind"] == "ptr" else {"kind": "void"}
                return {"k": "nullLit", "pt": pt}
            if ck == "PointerToBoolean":
                inner = self.convert_expr(src_node)
                src_ty, _ = self.parse_qual_type(src_node["type"])
                pt = src_ty["pointee"] if src_ty["kind"] == "ptr" else {"kind": "void"}
                return {"k": "ptrCmp", "op": "ne", "e1": inner, "e2": {"k": "nullLit", "pt": pt}}
            if ck == "IntegralToBoolean":
                inner = self.convert_expr(src_node)
                src_ty, _ = self.parse_qual_type(src_node["type"])
                return {"k": "binOp", "op": "ne", "ty": src_ty["intType"], "e1": inner, "e2": self._mk_zero(src_ty)}
            inner = self.convert_expr(src_node)
            if ck == "NoOp":
                return inner
            if dst["kind"] == "int":
                return {"k": "castInt", "dst": dst["intType"], "e": inner}
            if dst["kind"] == "ptr":
                inner = self._attach_malloc_plan(inner, dst)
                return {"k": "castPtr", "dst": dst["pointee"], "e": inner}
            return inner
        if kind == "UnaryOperator":
            op = node["opcode"]
            src_node = node["inner"][0]
            inner = self.convert_expr(src_node)
            if op == "&":
                return inner
            if op == "*":
                # Keep as an lvalue address; LValueToRValue emits `load` when read.
                return inner
            if op in ("++", "--"):
                delta = 1 if op == "++" else -1
                is_prefix = discard_val or not node.get("isPostfix", False)
                ty, _ = self.parse_qual_type(node["type"])
                if is_ptr_or_array_type(ty):
                    new_p = {"k": "arrayShift", "base": {"k": "load", "ty": ty, "addr": inner},
                             "idx": {"k": "intLit", "ty": PTRDIFF_T_TY["intType"], "v": str(delta)}}
                    if is_prefix:
                        return {"k": "store", "ty": ty, "addr": inner, "val": new_p}
                    old_p = {"k": "load", "ty": ty, "addr": inner}
                    return {
                        "k": "arrayShift",
                        "base": {"k": "store", "ty": ty, "addr": inner, "val": new_p},
                        "idx": {"k": "intLit", "ty": PTRDIFF_T_TY["intType"], "v": str(-delta)},
                    }
                else:
                    old_v = {"k": "load", "ty": ty, "addr": inner}
                    bop = "add" if delta == 1 else "sub"
                    new_v = {"k": "binOp", "op": bop, "ty": ty["intType"],
                             "e1": old_v, "e2": {"k": "intLit", "ty": ty["intType"], "v": "1"}}
                    st_expr = {"k": "store", "ty": ty, "addr": inner, "val": new_v}
                    if is_prefix:
                        return st_expr
                    inv_op = "sub" if delta == 1 else "add"
                    return {"k": "binOp", "op": inv_op, "ty": ty["intType"],
                            "e1": st_expr, "e2": {"k": "intLit", "ty": ty["intType"], "v": "1"}}
            op_map = {"-": "neg", "+": "plus", "~": "bitNot", "!": "logNot"}
            if op in op_map:
                t, _ = self.parse_qual_type(node["type"])
                return {"k": "unOp", "op": op_map[op], "ty": t["intType"], "e": inner}
            raise ValueError(f"Unsupported unary op: {op!r}")
        if kind == "CompoundAssignOperator":
            op = node["opcode"][:-1]  # strip trailing '='
            lhs_node = node["inner"][0]
            rhs_node = node["inner"][1]
            lhs_ty, _ = self.parse_qual_type(lhs_node["type"])
            lhs = self.convert_expr(lhs_node)
            rhs = self.convert_expr(rhs_node)
            op_map = {
                "+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem",
                "<<": "shl", ">>": "shr", "&": "bitAnd", "|": "bitOr", "^": "bitXor",
            }
            if is_ptr_or_array_type(lhs_ty) and op in ("+", "-"):
                idx = rhs
                if op == "-":
                    rt, _ = self.parse_qual_type(rhs_node["type"])
                    idx = {"k": "unOp", "op": "neg", "ty": rt["intType"], "e": rhs}
                new_p = {"k": "arrayShift", "base": {"k": "load", "ty": lhs_ty, "addr": lhs}, "idx": idx}
                return {"k": "store", "ty": lhs_ty, "addr": lhs, "val": new_p}
            comp_qt = node.get("computeLHSType") or node["type"]
            comp_ty, _ = self.parse_qual_type(comp_qt)
            cur = {"k": "load", "ty": lhs_ty, "addr": lhs}
            if lhs_ty != comp_ty and is_int_type(comp_ty):
                cur = {"k": "castInt", "dst": comp_ty["intType"], "e": cur}
            val = {"k": "binOp", "op": op_map[op], "ty": comp_ty["intType"], "e1": cur, "e2": rhs}
            if comp_ty != lhs_ty and is_int_type(lhs_ty):
                val = {"k": "castInt", "dst": lhs_ty["intType"], "e": val}
            return {"k": "store", "ty": lhs_ty, "addr": lhs, "val": val}
        if kind == "BinaryOperator":
            op = node["opcode"]
            lhs_node = node["inner"][0]
            rhs_node = node["inner"][1]
            lhs_ty, _ = self.parse_qual_type(lhs_node["type"])
            rhs_ty, _ = self.parse_qual_type(rhs_node["type"])
            lhs = self.convert_expr(lhs_node)
            rhs = self.convert_expr(rhs_node)
            if op == "=":
                dst, _ = self.parse_qual_type(node["type"])
                return {"k": "store", "ty": dst, "addr": lhs, "val": rhs}
            if op == ",":
                return {"k": "seq", "e1": lhs, "e2": rhs}
            if op == "&&":
                return {
                    "k": "ite",
                    "c": self._mk_to_bool(lhs_node),
                    "t": self._mk_to_bool(rhs_node),
                    "f": self._mk_zero(INT_TY),
                }
            if op == "||":
                return {
                    "k": "ite",
                    "c": self._mk_to_bool(lhs_node),
                    "t": {"k": "intLit", "ty": INT_TY["intType"], "v": "1"},
                    "f": self._mk_to_bool(rhs_node),
                }
            # Pointer arithmetic and comparisons
            if op == "+" and is_ptr_or_array_type(lhs_ty):
                return {"k": "arrayShift", "base": lhs, "idx": rhs}
            if op == "+" and is_ptr_or_array_type(rhs_ty):
                return {"k": "arrayShift", "base": rhs, "idx": lhs}
            if op == "-" and is_ptr_or_array_type(lhs_ty) and is_ptr_or_array_type(rhs_ty):
                return {"k": "ptrDiff", "e1": lhs, "e2": rhs}
            if op == "-" and is_ptr_or_array_type(lhs_ty):
                neg_rhs = {"k": "unOp", "op": "neg", "ty": rhs_ty["intType"], "e": rhs}
                return {"k": "arrayShift", "base": lhs, "idx": neg_rhs}
            cmp_map = {"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
            if op in cmp_map and (is_ptr_or_array_type(lhs_ty) or is_ptr_or_array_type(rhs_ty)):
                return {"k": "ptrCmp", "op": cmp_map[op], "e1": lhs, "e2": rhs}
            if op in cmp_map:
                # Use the promoted operand type so unsigned comparisons (`4294967295u > 0u`) stay unsigned.
                return {"k": "binOp", "op": cmp_map[op], "ty": lhs_ty["intType"], "e1": lhs, "e2": rhs}
            op_map = {
                "+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem",
                "<<": "shl", ">>": "shr", "&": "bitAnd", "|": "bitOr", "^": "bitXor",
            }
            if op in op_map:
                t, _ = self.parse_qual_type(node["type"])
                return {"k": "binOp", "op": op_map[op], "ty": t["intType"], "e1": lhs, "e2": rhs}
            raise ValueError(f"Unsupported binary op: {op!r}")
        if kind == "MemberExpr":
            base = self.convert_expr(node["inner"][0])
            bt, _ = self.parse_qual_type(node["inner"][0]["type"])
            tag = bt["pointee"]["tag"] if bt["kind"] == "ptr" else bt["tag"]
            return {"k": "memberShift", "base": base, "tag": tag, "fld": node["name"]}
        if kind == "ArraySubscriptExpr":
            l_node, r_node = node["inner"][0], node["inner"][1]
            lt, _ = self.parse_qual_type(l_node["type"])
            if is_ptr_or_array_type(lt):
                b, i = self.convert_expr(l_node), self.convert_expr(r_node)
            else:
                # Commutative subscripting: `1[a]`
                b, i = self.convert_expr(r_node), self.convert_expr(l_node)
            return {"k": "arrayShift", "base": b, "idx": i}
        if kind == "CallExpr":
            fn_node = node["inner"][0]
            arg_nodes = node["inner"][1:]
            # Recognize C standard library intrinsics
            fn_name = self._direct_callee_name(fn_node)
            if fn_name == "malloc" and len(arg_nodes) == 1:
                sz = self._eval_const_int(arg_nodes[0])
                if sz is None:
                    raise ValueError("malloc with non-constant size is not supported in converter")
                return {"k": "malloc", "plan": None, "sz": sz, "al": 8}
            if fn_name == "free" and len(arg_nodes) == 1:
                return {"k": "free", "p": self.convert_expr(arg_nodes[0])}
            if fn_name in ("memcpy", "memmove") and len(arg_nodes) == 3:
                n = self._eval_const_int(arg_nodes[2])
                if n is None:
                    raise ValueError(f"{fn_name} with non-constant byte count is not supported in converter")
                return {
                    "k": fn_name,
                    "dst": self.convert_expr(arg_nodes[0]),
                    "src": self.convert_expr(arg_nodes[1]),
                    "n": n,
                }
            fn = self.convert_expr(fn_node)
            args = [self.convert_expr(a) for a in arg_nodes]
            return {"k": "call", "fn": fn, "args": args, "sig": None}
        if kind == "ConditionalOperator":
            return {
                "k": "ite",
                "c": self.convert_expr(node["inner"][0]),
                "t": self.convert_expr(node["inner"][1]),
                "f": self.convert_expr(node["inner"][2]),
            }
        raise ValueError(f"Unsupported expression kind: {kind!r}")

    def _direct_callee_name(self, fn_node: Dict[str, Any]) -> Optional[str]:
        cur = fn_node
        while cur.get("kind") in ("ImplicitCastExpr", "ParenExpr"):
            cur = cur["inner"][0]
        if cur.get("kind") == "DeclRefExpr":
            ref = cur.get("referencedDecl", {})
            if ref.get("kind") == "FunctionDecl":
                return ref.get("name")
        return None

    def _desugar_local_init(self, did: int, ty: Dict[str, Any], init_node: Dict[str, Any]) -> Tuple[Optional[Dict[str, Any]], List[Dict[str, Any]]]:
        if init_node.get("kind") == "InitListExpr":
            extras: List[Dict[str, Any]] = []
            elems = init_node.get("inner", [])
            if ty["kind"] == "array" and ty["len"] is not None:
                for i in range(ty["len"]):
                    val = self.convert_expr(elems[i]) if i < len(elems) else self._mk_zero(ty["elem"])
                    addr = {
                        "k": "arrayShift",
                        "base": {"k": "arrayDecay", "e": {"k": "varAddr", "decl": did}},
                        "idx": {"k": "intLit", "ty": INT_TY["intType"], "v": str(i)},
                    }
                    extras.append({"k": "expr", "e": {"k": "store", "ty": ty["elem"], "addr": addr, "val": val}})
                return None, extras
            if ty["kind"] == "struct":
                td = self.tag_map.get(ty["tag"])
                if td is not None:
                    for i, fd in enumerate(td["fields"]):
                        val = self.convert_expr(elems[i]) if i < len(elems) else self._mk_zero(fd["ty"])
                        addr = {
                            "k": "memberShift",
                            "base": {"k": "varAddr", "decl": did},
                            "tag": ty["tag"],
                            "fld": fd["name"],
                        }
                        extras.append({"k": "expr", "e": {"k": "store", "ty": fd["ty"], "addr": addr, "val": val}})
                    return None, extras
            raise ValueError(f"Unsupported local InitListExpr for type {ty!r}")
        return self.convert_expr(init_node), []

    def convert_decl_stmt(self, node: Dict[str, Any]) -> List[Dict[str, Any]]:
        out: List[Dict[str, Any]] = []
        for v in node.get("inner", []):
            if v.get("kind") != "VarDecl":
                continue
            ty, is_const = self.parse_qual_type(v["type"])
            if v.get("storageClass") == "static":
                mangled = f"{self.cur_fn_name}__static_{v['name']}_{self.get_decl_id(v['id'])}"
                init_node = v["inner"][0] if v.get("inner") else None
                init_bytes = self._encode_const_init(ty, init_node) if init_node is not None else []
                self._register_global(mangled, ty, is_const, init_bytes, v.get("id", ""))
                continue
            did = self.get_decl_id(v["id"])
            init_expr = None
            extras: List[Dict[str, Any]] = []
            if v.get("inner"):
                init_expr, extras = self._desugar_local_init(did, ty, v["inner"][0])
            out.append({
                "k": "decl",
                "declId": did,
                "name": v["name"],
                "ty": ty,
                "init": init_expr,
                "isConst": is_const,
            })
            out.extend(extras)
        return out

    def convert_stmt_list(self, nodes: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
        stmts: List[Dict[str, Any]] = []
        for c in nodes:
            if c.get("kind") == "DeclStmt":
                stmts.extend(self.convert_decl_stmt(c))
            else:
                stmts.append(self.convert_stmt(c))
        return stmts

    def convert_stmt(self, node: Dict[str, Any]) -> Dict[str, Any]:
        kind = node.get("kind")
        if kind == "NullStmt":
            return {"k": "skip"}
        if kind == "CompoundStmt":
            sid = self.next_scope
            self.next_scope += 1
            return {"k": "block", "scopeId": sid, "stmts": self.convert_stmt_list(node.get("inner", []))}
        if kind == "DeclStmt":
            decls = self.convert_decl_stmt(node)
            if len(decls) == 1:
                return decls[0]
            sid = self.next_scope
            self.next_scope += 1
            return {"k": "block", "scopeId": sid, "stmts": decls}
        if kind == "ReturnStmt":
            val = self.convert_expr(node["inner"][0]) if node.get("inner") else None
            return {"k": "return", "val": val}
        if kind == "IfStmt":
            inner = node["inner"]
            return {
                "k": "if",
                "cond": self.convert_expr(inner[0]),
                "then": self.convert_stmt(inner[1]),
                "else": self.convert_stmt(inner[2]) if len(inner) > 2 else None,
            }
        if kind == "WhileStmt":
            inner = node["inner"]
            return {
                "k": "while",
                "cond": self.convert_expr(inner[0]),
                "body": self.convert_stmt(inner[1]),
            }
        if kind == "DoStmt":
            inner = node["inner"]
            body = self.convert_stmt(inner[0])
            cond = self.convert_expr(inner[1])
            sid = self.next_scope
            self.next_scope += 1
            return {"k": "block", "scopeId": sid, "stmts": [body, {"k": "while", "cond": cond, "body": body}]}
        if kind == "ForStmt":
            inner = node["inner"]
            init_node = inner[0] if len(inner) > 0 and inner[0] else None
            cond_node = inner[2] if len(inner) > 2 and inner[2] else None
            step_node = inner[3] if len(inner) > 3 and inner[3] else None
            body_node = inner[-1]
            init_stmt = None
            if init_node is not None and init_node.get("kind") != "NullStmt":
                init_stmt = self.convert_stmt(init_node)
            return {
                "k": "for",
                "init": init_stmt,
                "cond": self.convert_expr(cond_node) if cond_node else None,
                "step": self.convert_expr(step_node, discard_val=True) if step_node else None,
                "body": self.convert_stmt(body_node),
            }
        if kind == "BreakStmt":
            return {"k": "break"}
        if kind == "ContinueStmt":
            return {"k": "continue"}
        if kind == "LabelStmt":
            lbl_name = node["name"]
            body = self.convert_stmt(node["inner"][0]) if node.get("inner") else {"k": "skip"}
            return {"k": "label", "label": lbl_name, "body": body}
        if kind == "GotoStmt":
            tid = node.get("targetLabelDeclId", "")
            lbl = self.label_names.get(tid, tid)
            return {"k": "goto", "label": lbl}
        return {"k": "expr", "e": self.convert_expr(node, discard_val=True)}


def main() -> None:
    parser = argparse.ArgumentParser(description="Convert Clang JSON AST to c11-iris RawTU JSON.")
    parser.add_argument("-o", "--output", help="Output JSON file path (default: stdout)")
    args = parser.parse_args()
    ast = json.load(sys.stdin)
    raw_tu = Converter().convert_tu(ast)
    out_txt = json.dumps(raw_tu, indent=2) + "\n"
    if args.output:
        with open(args.output, "w", encoding="utf-8") as f:
            f.write(out_txt)
    else:
        sys.stdout.write(out_txt)


if __name__ == "__main__":
    main()
