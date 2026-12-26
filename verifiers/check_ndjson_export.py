#!/usr/bin/env python3
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
"""Shared complete recursive structural validator for Lean 4 NDJSON exports.

Invoked by `lean/verify_lean.sh` and
`audit/tamper_suite.py` (single source of truth). Runs under `python3 -O -B`
with zero AST `assert` statements, zero broad `except` clauses, and zero floats.

Enforces across EVERY supported lean4export 3.1.0 record variant:
  - Distinct requested target theorem names (rejects duplicate CLI targets).
  - Strict binary NDJSON line framing: reads raw bytes, splits strictly on LF
    (`\n`), requires every record (including the final record) to end with LF
    or CRLF (`\r\n`), rejects bare CR (`\r`), blank lines, and non-RFC-8259
    whitespace (such as U+00A0, U+2003, `\v`, `\f`).
  - Strict JSON decoding: rejects duplicate keys, floating-point literals, NaN/Inf.
  - Exactly one initial `meta` header record on record 1 with exact schema and
    format version `"3.1.0"`.
  - Exact permitted top-level and nested keysets for EVERY supported record
    variant (rejects missing required fields, unexpected extra fields, and
    ambiguous multi-tag records such as simultaneous `thm` + `axiom`).
  - Genuine Lean 4.36.0 `mdata.data` schema: a JSON object mapping non-empty
    string keys to string values (rejecting fabricated lists or non-string values).
  - Strict enum & range validation (`binderInfo`, `def.safety`, `def.hints` with
    `UInt32` bound `0 <= regular <= 4294967295`, `quot.kind`) and strict ASCII
    decimal digits for `natVal` (rejecting Unicode digits).
  - Strict non-boolean non-negative integer typing (`type(x) is int and x >= 0`)
    across ALL outer and nested ID, index, count, hint, and reference fields.
  - Global uniqueness of `in` name IDs, `il` level IDs, `ie` expression IDs,
    and declared constant names (rejecting duplicate theorem declarations).
  - Full reference existence: every referenced name, level, and expression ID
    must exist, and a final pass resolves all declaration-bearing references
    (`const.name`, `proj.typeName`, `all`, `ctors`, `induct`, `rule.ctor`)
    against the table of actually declared constants.
  - Tagged structural `Name` tuples rejecting embedded `.` component spoofing.
  - Exact single-occurrence coverage of all distinct target theorems and strict
    3-axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`).
"""

import json
import pathlib
import sys


ALLOWED_AXIOMS = {
    (("str", "propext"),),
    (("str", "Classical"), ("str", "choice")),
    (("str", "Quot"), ("str", "sound")),
}

ALLOWED_RECORD_KEYSETS = {
    ("meta",),
    ("in", "str"),
    ("in", "num"),
    ("il", "succ"),
    ("il", "max"),
    ("il", "imax"),
    ("il", "param"),
    ("ie", "sort"),
    ("bvar", "ie"),
    ("const", "ie"),
    ("app", "ie"),
    ("ie", "lam"),
    ("forallE", "ie"),
    ("ie", "letE"),
    ("ie", "proj"),
    ("ie", "natVal"),
    ("ie", "strVal"),
    ("ie", "mdata"),
    ("thm",),
    ("def",),
    ("axiom",),
    ("inductive",),
    ("quot",),
    ("opaque",),
}

ALLOWED_BINDER_INFOS = {"default", "implicit", "strictImplicit", "instImplicit"}
ALLOWED_DEF_SAFETIES = {"safe", "unsafe", "partial"}
ALLOWED_QUOT_KINDS = {"type", "ctor", "lift", "ind"}
UINT32_MAX = 4294967295
# Within a single LF/CRLF-framed NDJSON record, only space and tab are RFC 8259 JSON whitespace.
RFC8259_LINE_WS = frozenset(" \t")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def is_strict_int(x):
    return type(x) is int


def req_nonneg_int(x, label, lineno):
    require(is_strict_int(x) and x >= 0, f"Bad non-negative strict int {label}={x!r} at line {lineno}")
    return x


def req_uint32(x, label, lineno):
    require(
        is_strict_int(x) and 0 <= x <= UINT32_MAX,
        f"Bad UInt32 {label}={x!r} (must satisfy 0 <= x <= {UINT32_MAX}) at line {lineno}",
    )
    return x


def req_bool(x, label, lineno):
    require(type(x) is bool, f"Bad bool {label}={x!r} at line {lineno}")
    return x


def req_str(x, label, lineno):
    require(type(x) is str, f"Bad str {label}={x!r} at line {lineno}")
    return x


def req_ascii_nonempty_str(x, label, lineno):
    s = req_str(x, label, lineno)
    require(len(s) > 0 and s.isascii(), f"Bad non-empty ASCII str {label}={x!r} at line {lineno}")
    return s


def req_ascii_digits(x, label, lineno):
    s = req_str(x, label, lineno)
    require(len(s) > 0 and s.isascii() and s.isdigit(),
            f"Bad ASCII decimal digits {label}={x!r} at line {lineno}")
    return s


def req_exact_keys(rec, expected_keys, label, lineno):
    require(isinstance(rec, dict), f"Non-dict {label} at line {lineno}")
    actual = set(rec.keys())
    if actual != expected_keys:
        missing = sorted(expected_keys - actual)
        extra = sorted(actual - expected_keys)
        raise RuntimeError(
            f"Schema keyset mismatch for {label} at line {lineno}: missing={missing}, extra={extra}"
        )


def req_name_ref(x, names, label, lineno):
    require(is_strict_int(x) and x in names, f"Bad or nonexistent name ref {label}={x!r} at line {lineno}")
    return x


def req_level_ref(x, levels, label, lineno):
    require(is_strict_int(x) and x in levels, f"Bad or nonexistent level ref {label}={x!r} at line {lineno}")
    return x


def req_expr_ref(x, exprs, label, lineno):
    require(is_strict_int(x) and x in exprs, f"Bad or nonexistent expr ref {label}={x!r} at line {lineno}")
    return x


def req_name_list(vals, names, label, lineno):
    require(isinstance(vals, list), f"Non-list {label} at line {lineno}")
    out = []
    for idx, v in enumerate(vals):
        out.append(req_name_ref(v, names, f"{label}[{idx}]", lineno))
    return out


def req_level_list(vals, levels, label, lineno):
    require(isinstance(vals, list), f"Non-list {label} at line {lineno}")
    for idx, v in enumerate(vals):
        req_level_ref(v, levels, f"{label}[{idx}]", lineno)


def validate_meta_record(meta_rec, lineno):
    req_exact_keys(meta_rec, {"exporter", "format", "lean"}, "meta", lineno)
    exp = meta_rec["exporter"]
    req_exact_keys(exp, {"name", "version"}, "meta.exporter", lineno)
    req_ascii_nonempty_str(exp["name"], "meta.exporter.name", lineno)
    req_ascii_nonempty_str(exp["version"], "meta.exporter.version", lineno)
    fmt = meta_rec["format"]
    req_exact_keys(fmt, {"version"}, "meta.format", lineno)
    fmt_ver = req_ascii_nonempty_str(fmt["version"], "meta.format.version", lineno)
    require(fmt_ver == "3.1.0", f"Unsupported meta.format.version={fmt_ver!r} at line {lineno}")
    ln_info = meta_rec["lean"]
    req_exact_keys(ln_info, {"githash", "version"}, "meta.lean", lineno)
    req_ascii_nonempty_str(ln_info["githash"], "meta.lean.githash", lineno)
    req_ascii_nonempty_str(ln_info["version"], "meta.lean.version", lineno)


def validate_def_hints(hints, lineno):
    if type(hints) is str:
        require(hints in ("opaque", "abbrev"),
                f"Invalid def.hints string {hints!r} at line {lineno}")
    elif isinstance(hints, dict):
        req_exact_keys(hints, {"regular"}, "def.hints", lineno)
        req_uint32(hints["regular"], "def.hints.regular", lineno)
    else:
        raise RuntimeError(f"Invalid def.hints value {hints!r} at line {lineno}")


def validate_mdata_payload(rec, exprs, lineno):
    """Validate genuine Lean 4.36.0 lean4export mdata schema:
    `{"data": { "<name>": "<DataValue repr>", ... }, "expr": <ie>}`.
    """
    req_exact_keys(rec, {"data", "expr"}, "mdata", lineno)
    req_expr_ref(rec["expr"], exprs, "mdata.expr", lineno)
    data = rec["data"]
    require(isinstance(data, dict), f"Non-object mdata.data at line {lineno}: {type(data).__name__}")
    for k, v in data.items():
        require(type(k) is str and len(k) > 0, f"Invalid mdata.data key {k!r} at line {lineno}")
        require(type(v) is str, f"Non-string mdata.data[{k!r}] value {v!r} at line {lineno}")


def reject_duplicate_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise RuntimeError(f"Duplicate JSON key in NDJSON record: {k!r}")
        out[k] = v
    return out


def reject_float(tok):
    raise RuntimeError(f"Unexpected floating-point literal in NDJSON record: {tok!r}")


def reject_constant(tok):
    raise RuntimeError(f"Unexpected non-finite JSON constant in NDJSON record: {tok!r}")


def decode_ndjson_record_bytes(rec_bytes, lineno):
    """Decode one LF-split record, allowing a single preceding CR (CRLF), rejecting bare CR, blanks, and non-RFC-8259 ws."""
    if rec_bytes.endswith(b"\r"):
        rec_bytes = rec_bytes[:-1]
    require(b"\r" not in rec_bytes, f"Bare CR character rejected in NDJSON record at line {lineno}")
    line = rec_bytes.decode("utf-8")
    require(len(line) > 0, f"Blank NDJSON record rejected at line {lineno}")
    i = 0
    n = len(line)
    while i < n and line[i] in RFC8259_LINE_WS:
        i += 1
    require(i < n, f"Blank whitespace-only NDJSON record rejected at line {lineno}")
    j = n - 1
    while j >= i and line[j] in RFC8259_LINE_WS:
        j -= 1
    require(
        line[i] == "{" and line[j] == "}",
        f"Invalid non-RFC-8259 whitespace or non-object framing in NDJSON record at line {lineno}",
    )
    return line


def validate_ndjson_export(ndjson_path, targets):
    require(len(targets) > 0, "No target theorem names provided")
    target_tuples = []
    seen_targets = set()
    for t in targets:
        require(type(t) is str and len(t) > 0, f"Invalid target theorem name: {t!r}")
        tt = tuple(("str", seg) for seg in t.split("."))
        require(tt not in seen_targets, f"Duplicate requested target theorem: {t!r}")
        seen_targets.add(tt)
        target_tuples.append(tt)

    names = {0: ()}
    levels = {0}
    exprs = set()
    declared_names = set()
    decl_refs_to_resolve = []
    found_thms = set()
    found_axioms = set()
    record_idx = 0
    saw_meta = False

    def register_decl(nid, kind, lineno):
        nm = names[nid]
        require(nm not in declared_names, f"Duplicate declaration name {nm!r} ({kind}) at line {lineno}")
        declared_names.add(nm)
        return nm

    with pathlib.Path(ndjson_path).open("rb") as fh:
        raw_bytes = fh.read()
        require(len(raw_bytes) > 0, "Empty NDJSON export")
        require(raw_bytes.endswith(b"\n"), "NDJSON export must terminate every record with LF")
        for lineno, rec_bytes in enumerate(raw_bytes[:-1].split(b"\n"), 1):
            line = decode_ndjson_record_bytes(rec_bytes, lineno)
            record_idx += 1
            obj = json.loads(
                line,
                object_pairs_hook=reject_duplicate_keys,
                parse_float=reject_float,
                parse_constant=reject_constant,
            )
            require(isinstance(obj, dict), f"Non-object JSON at line {lineno}")
            ks = tuple(sorted(obj.keys()))
            require(
                ks in ALLOWED_RECORD_KEYSETS,
                f"Ambiguous or unsupported NDJSON record keys {ks} at line {lineno}",
            )

            # ---- Exactly one initial meta header on record 1 ----
            if record_idx == 1:
                require(ks == ("meta",), f"Missing initial meta header record at line {lineno} (got {ks})")
                validate_meta_record(obj["meta"], lineno)
                saw_meta = True
                continue
            if ks == ("meta",):
                raise RuntimeError(f"Duplicate meta header record at line {lineno}")

            # ---- Names ----
            if ks == ("in", "str"):
                nid = obj["in"]
                require(is_strict_int(nid) and nid > 0, f"Bad name id {nid!r} at line {lineno}")
                require(nid not in names, f"Duplicate name id {nid} at line {lineno}")
                rec = obj["str"]
                req_exact_keys(rec, {"pre", "str"}, "in.str", lineno)
                pre = req_name_ref(rec["pre"], names, "str.pre", lineno)
                seg = req_str(rec["str"], "str.str", lineno)
                require("." not in seg, f"Dotted str component spoof rejected: {seg!r} at line {lineno}")
                names[nid] = names[pre] + (("str", seg),)

            elif ks == ("in", "num"):
                nid = obj["in"]
                require(is_strict_int(nid) and nid > 0, f"Bad name id {nid!r} at line {lineno}")
                require(nid not in names, f"Duplicate name id {nid} at line {lineno}")
                rec = obj["num"]
                req_exact_keys(rec, {"pre", "i"}, "in.num", lineno)
                pre = req_name_ref(rec["pre"], names, "num.pre", lineno)
                num = req_nonneg_int(rec["i"], "num.i", lineno)
                names[nid] = names[pre] + (("num", num),)

            # ---- Levels ----
            elif ks == ("il", "succ"):
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                req_level_ref(obj["succ"], levels, "il.succ", lineno)
                levels.add(lid)

            elif ks in (("il", "max"), ("il", "imax")):
                tag = "max" if ks == ("il", "max") else "imax"
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                pair = obj[tag]
                require(isinstance(pair, list) and len(pair) == 2, f"Bad il.{tag} pair at line {lineno}")
                req_level_ref(pair[0], levels, f"il.{tag}[0]", lineno)
                req_level_ref(pair[1], levels, f"il.{tag}[1]", lineno)
                levels.add(lid)

            elif ks == ("il", "param"):
                lid = obj["il"]
                require(is_strict_int(lid) and lid > 0, f"Bad level id {lid!r} at line {lineno}")
                require(lid not in levels, f"Duplicate level id {lid} at line {lineno}")
                req_name_ref(obj["param"], names, "il.param", lineno)
                levels.add(lid)

            # ---- Expressions ----
            elif ks == ("ie", "sort"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_level_ref(obj["sort"], levels, "ie.sort", lineno)
                exprs.add(eid)

            elif ks == ("bvar", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_nonneg_int(obj["bvar"], "ie.bvar", lineno)
                exprs.add(eid)

            elif ks == ("const", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["const"]
                req_exact_keys(rec, {"name", "us"}, "const", lineno)
                cid = req_name_ref(rec["name"], names, "const.name", lineno)
                req_level_list(rec["us"], levels, "const.us", lineno)
                decl_refs_to_resolve.append((names[cid], "const.name", lineno))
                exprs.add(eid)

            elif ks == ("app", "ie"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["app"]
                req_exact_keys(rec, {"fn", "arg"}, "app", lineno)
                req_expr_ref(rec["fn"], exprs, "app.fn", lineno)
                req_expr_ref(rec["arg"], exprs, "app.arg", lineno)
                exprs.add(eid)

            elif ks in (("ie", "lam"), ("forallE", "ie")):
                tag = "lam" if ks == ("ie", "lam") else "forallE"
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj[tag]
                req_exact_keys(rec, {"name", "type", "body", "binderInfo"}, tag, lineno)
                req_name_ref(rec["name"], names, f"{tag}.name", lineno)
                req_expr_ref(rec["type"], exprs, f"{tag}.type", lineno)
                req_expr_ref(rec["body"], exprs, f"{tag}.body", lineno)
                bi = req_str(rec["binderInfo"], f"{tag}.binderInfo", lineno)
                require(bi in ALLOWED_BINDER_INFOS,
                        f"Invalid {tag}.binderInfo={bi!r} at line {lineno}")
                exprs.add(eid)

            elif ks == ("ie", "letE"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["letE"]
                req_exact_keys(rec, {"name", "type", "value", "body", "nondep"}, "letE", lineno)
                req_name_ref(rec["name"], names, "letE.name", lineno)
                req_expr_ref(rec["type"], exprs, "letE.type", lineno)
                req_expr_ref(rec["value"], exprs, "letE.value", lineno)
                req_expr_ref(rec["body"], exprs, "letE.body", lineno)
                req_bool(rec["nondep"], "letE.nondep", lineno)
                exprs.add(eid)

            elif ks == ("ie", "proj"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                rec = obj["proj"]
                req_exact_keys(rec, {"typeName", "idx", "struct"}, "proj", lineno)
                tid = req_name_ref(rec["typeName"], names, "proj.typeName", lineno)
                req_nonneg_int(rec["idx"], "proj.idx", lineno)
                req_expr_ref(rec["struct"], exprs, "proj.struct", lineno)
                decl_refs_to_resolve.append((names[tid], "proj.typeName", lineno))
                exprs.add(eid)

            elif ks == ("ie", "natVal"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_ascii_digits(obj["natVal"], "ie.natVal", lineno)
                exprs.add(eid)

            elif ks == ("ie", "strVal"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                req_str(obj["strVal"], "ie.strVal", lineno)
                exprs.add(eid)

            elif ks == ("ie", "mdata"):
                eid = req_nonneg_int(obj["ie"], "ie", lineno)
                require(eid not in exprs, f"Duplicate expr id {eid} at line {lineno}")
                validate_mdata_payload(obj["mdata"], exprs, lineno)
                exprs.add(eid)

            # ---- Declarations ----
            elif ks == ("thm",):
                rec = obj["thm"]
                req_exact_keys(rec, {"all", "levelParams", "name", "type", "value"}, "thm", lineno)
                nid = req_name_ref(rec["name"], names, "thm.name", lineno)
                req_expr_ref(rec["type"], exprs, "thm.type", lineno)
                req_expr_ref(rec["value"], exprs, "thm.value", lineno)
                req_name_list(rec["levelParams"], names, "thm.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "thm.all", lineno)
                require(nid in all_ids, f"thm.name not present in thm.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "thm.all", lineno))
                nm = register_decl(nid, "thm", lineno)
                found_thms.add(nm)

            elif ks == ("axiom",):
                rec = obj["axiom"]
                req_exact_keys(rec, {"isUnsafe", "levelParams", "name", "type"}, "axiom", lineno)
                nid = req_name_ref(rec["name"], names, "axiom.name", lineno)
                req_expr_ref(rec["type"], exprs, "axiom.type", lineno)
                req_name_list(rec["levelParams"], names, "axiom.levelParams", lineno)
                req_bool(rec["isUnsafe"], "axiom.isUnsafe", lineno)
                nm = register_decl(nid, "axiom", lineno)
                found_axioms.add(nm)

            elif ks == ("def",):
                rec = obj["def"]
                req_exact_keys(rec, {"all", "hints", "levelParams", "name", "safety", "type", "value"}, "def", lineno)
                nid = req_name_ref(rec["name"], names, "def.name", lineno)
                req_expr_ref(rec["type"], exprs, "def.type", lineno)
                req_expr_ref(rec["value"], exprs, "def.value", lineno)
                req_name_list(rec["levelParams"], names, "def.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "def.all", lineno)
                require(nid in all_ids, f"def.name not present in def.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "def.all", lineno))
                safety = req_str(rec["safety"], "def.safety", lineno)
                require(safety in ALLOWED_DEF_SAFETIES,
                        f"Invalid def.safety={safety!r} at line {lineno}")
                validate_def_hints(rec["hints"], lineno)
                register_decl(nid, "def", lineno)

            elif ks == ("opaque",):
                rec = obj["opaque"]
                req_exact_keys(rec, {"all", "isUnsafe", "levelParams", "name", "type", "value"}, "opaque", lineno)
                nid = req_name_ref(rec["name"], names, "opaque.name", lineno)
                req_expr_ref(rec["type"], exprs, "opaque.type", lineno)
                req_expr_ref(rec["value"], exprs, "opaque.value", lineno)
                req_name_list(rec["levelParams"], names, "opaque.levelParams", lineno)
                all_ids = req_name_list(rec["all"], names, "opaque.all", lineno)
                require(nid in all_ids, f"opaque.name not present in opaque.all at line {lineno}")
                for aid in all_ids:
                    decl_refs_to_resolve.append((names[aid], "opaque.all", lineno))
                req_bool(rec["isUnsafe"], "opaque.isUnsafe", lineno)
                register_decl(nid, "opaque", lineno)

            elif ks == ("quot",):
                rec = obj["quot"]
                req_exact_keys(rec, {"kind", "levelParams", "name", "type"}, "quot", lineno)
                nid = req_name_ref(rec["name"], names, "quot.name", lineno)
                req_expr_ref(rec["type"], exprs, "quot.type", lineno)
                req_name_list(rec["levelParams"], names, "quot.levelParams", lineno)
                qk = req_str(rec["kind"], "quot.kind", lineno)
                require(qk in ALLOWED_QUOT_KINDS, f"Invalid quot.kind={qk!r} at line {lineno}")
                register_decl(nid, "quot", lineno)

            elif ks == ("inductive",):
                rec = obj["inductive"]
                req_exact_keys(rec, {"types", "ctors", "recs"}, "inductive", lineno)
                types_list = rec["types"]
                ctors_list = rec["ctors"]
                recs_list = rec["recs"]
                require(isinstance(types_list, list) and isinstance(ctors_list, list) and isinstance(recs_list, list),
                        f"Bad inductive lists at line {lineno}")
                for t_idx, it in enumerate(types_list):
                    req_exact_keys(
                        it,
                        {"all", "ctors", "isRec", "isReflexive", "isUnsafe", "levelParams",
                         "name", "numIndices", "numNested", "numParams", "type"},
                        f"inductive.types[{t_idx}]", lineno,
                    )
                    nid = req_name_ref(it["name"], names, f"inductive.types[{t_idx}].name", lineno)
                    req_expr_ref(it["type"], exprs, f"inductive.types[{t_idx}].type", lineno)
                    req_name_list(it["levelParams"], names, f"inductive.types[{t_idx}].levelParams", lineno)
                    for aid in req_name_list(it["all"], names, f"inductive.types[{t_idx}].all", lineno):
                        decl_refs_to_resolve.append((names[aid], f"inductive.types[{t_idx}].all", lineno))
                    for cid in req_name_list(it["ctors"], names, f"inductive.types[{t_idx}].ctors", lineno):
                        decl_refs_to_resolve.append((names[cid], f"inductive.types[{t_idx}].ctors", lineno))
                    req_nonneg_int(it["numParams"], f"inductive.types[{t_idx}].numParams", lineno)
                    req_nonneg_int(it["numIndices"], f"inductive.types[{t_idx}].numIndices", lineno)
                    req_nonneg_int(it["numNested"], f"inductive.types[{t_idx}].numNested", lineno)
                    req_bool(it["isRec"], f"inductive.types[{t_idx}].isRec", lineno)
                    req_bool(it["isReflexive"], f"inductive.types[{t_idx}].isReflexive", lineno)
                    req_bool(it["isUnsafe"], f"inductive.types[{t_idx}].isUnsafe", lineno)
                    register_decl(nid, "inductive.type", lineno)
                for c_idx, ct in enumerate(ctors_list):
                    req_exact_keys(
                        ct,
                        {"cidx", "induct", "isUnsafe", "levelParams", "name",
                         "numFields", "numParams", "type"},
                        f"inductive.ctors[{c_idx}]", lineno,
                    )
                    nid = req_name_ref(ct["name"], names, f"inductive.ctors[{c_idx}].name", lineno)
                    ind_id = req_name_ref(ct["induct"], names, f"inductive.ctors[{c_idx}].induct", lineno)
                    decl_refs_to_resolve.append((names[ind_id], f"inductive.ctors[{c_idx}].induct", lineno))
                    req_expr_ref(ct["type"], exprs, f"inductive.ctors[{c_idx}].type", lineno)
                    req_name_list(ct["levelParams"], names, f"inductive.ctors[{c_idx}].levelParams", lineno)
                    req_nonneg_int(ct["cidx"], f"inductive.ctors[{c_idx}].cidx", lineno)
                    req_nonneg_int(ct["numParams"], f"inductive.ctors[{c_idx}].numParams", lineno)
                    req_nonneg_int(ct["numFields"], f"inductive.ctors[{c_idx}].numFields", lineno)
                    req_bool(ct["isUnsafe"], f"inductive.ctors[{c_idx}].isUnsafe", lineno)
                    register_decl(nid, "inductive.ctor", lineno)
                for r_idx, rr in enumerate(recs_list):
                    req_exact_keys(
                        rr,
                        {"all", "isUnsafe", "k", "levelParams", "name", "numIndices",
                         "numMinors", "numMotives", "numParams", "rules", "type"},
                        f"inductive.recs[{r_idx}]", lineno,
                    )
                    nid = req_name_ref(rr["name"], names, f"inductive.recs[{r_idx}].name", lineno)
                    req_expr_ref(rr["type"], exprs, f"inductive.recs[{r_idx}].type", lineno)
                    req_name_list(rr["levelParams"], names, f"inductive.recs[{r_idx}].levelParams", lineno)
                    for aid in req_name_list(rr["all"], names, f"inductive.recs[{r_idx}].all", lineno):
                        decl_refs_to_resolve.append((names[aid], f"inductive.recs[{r_idx}].all", lineno))
                    req_nonneg_int(rr["numParams"], f"inductive.recs[{r_idx}].numParams", lineno)
                    req_nonneg_int(rr["numIndices"], f"inductive.recs[{r_idx}].numIndices", lineno)
                    req_nonneg_int(rr["numMotives"], f"inductive.recs[{r_idx}].numMotives", lineno)
                    req_nonneg_int(rr["numMinors"], f"inductive.recs[{r_idx}].numMinors", lineno)
                    req_bool(rr["k"], f"inductive.recs[{r_idx}].k", lineno)
                    req_bool(rr["isUnsafe"], f"inductive.recs[{r_idx}].isUnsafe", lineno)
                    rules = rr["rules"]
                    require(isinstance(rules, list), f"Bad inductive.recs[{r_idx}].rules at line {lineno}")
                    for rl_idx, rl in enumerate(rules):
                        req_exact_keys(rl, {"ctor", "nfields", "rhs"}, f"inductive.recs[{r_idx}].rules[{rl_idx}]", lineno)
                        cid = req_name_ref(rl["ctor"], names, f"inductive.recs[{r_idx}].rules[{rl_idx}].ctor", lineno)
                        decl_refs_to_resolve.append((names[cid], f"inductive.recs[{r_idx}].rules[{rl_idx}].ctor", lineno))
                        req_nonneg_int(rl["nfields"], f"inductive.recs[{r_idx}].rules[{rl_idx}].nfields", lineno)
                        req_expr_ref(rl["rhs"], exprs, f"inductive.recs[{r_idx}].rules[{rl_idx}].rhs", lineno)
                    register_decl(nid, "inductive.rec", lineno)

    require(saw_meta, "Empty NDJSON export (missing initial meta header)")

    for ref_name, label, lineno in decl_refs_to_resolve:
        require(
            ref_name in declared_names,
            f"Unresolved declaration reference {ref_name!r} in {label} at line {lineno}",
        )

    bad_axioms = found_axioms - ALLOWED_AXIOMS
    require(not bad_axioms, f"Unpermitted axioms in NDJSON export: {sorted(bad_axioms)}")
    missing = [targets[i] for i, tt in enumerate(target_tuples) if tt not in found_thms]
    require(not missing, f"Missing target theorems in NDJSON export: {missing}")
    return len(seen_targets), len(found_axioms), len(declared_names)


def main():
    if len(sys.argv) < 3:
        raise RuntimeError("Usage: check_ndjson_export.py <ndjson_file> <target1> [<target2> ...]")
    ndjson_path = sys.argv[1]
    targets = sys.argv[2:]
    n_targets, n_axioms, n_decls = validate_ndjson_export(ndjson_path, targets)
    print(
        f"NDJSON_STRUCTURAL_EXPORT_OK: {n_targets}/{n_targets} distinct target thms verified, "
        f"axioms={n_axioms} (strictly allowed), unique_decls={n_decls}"
    )


if __name__ == "__main__":
    main()
