#!/usr/bin/env python3
"""Complete kernel axiom gate for ArithmeticJets.

1. Dynamically parses `ArithmeticJets.lean` and any `ArithmeticJets/**/*.lean` modules
   (after stripping `--` line comments and nested `/- ... -/` block comments, tracking
   `namespace`, `section`, `mutual`, and `end` scopes) to discover all `theorem` and
   `lemma` declarations.
2. Fails if any discovered `theorem` or `lemma` is missing from `scripts/AuditAxioms.lean`.
3. Parses the `#print axioms` output produced by `lake env lean scripts/AuditAxioms.lean`
   (passed as a file path argument or piped on stdin) and fails if:
   - the output contains any unexpected text, warnings, or malformed records,
   - any discovered `theorem` or `lemma` is missing from the kernel report, or
   - any audited declaration depends on any axiom outside
     `{'propext', 'Classical.choice', 'Quot.sound'}` (explicitly rejecting `sorryAx`,
     `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms).
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
AUDIT_LEAN = ROOT / "scripts" / "AuditAxioms.lean"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPLICIT_BANNED = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})

IDENT = r"(?:«[^»]+»|[^\s:({⦃\[\]])+"
MODIFIERS = (
    r"(?:@\[[^\]]*\]\s*"
    r"|(?:private|protected|public|noncomputable|irreducible|scoped|local|unsafe|partial)\s+)*"
)
NS_RE = re.compile(rf"^{MODIFIERS}namespace\s+({IDENT})\s*$")
SEC_RE = re.compile(rf"^{MODIFIERS}section(?:\s+({IDENT}))?\s*$")
MUTUAL_RE = re.compile(rf"^{MODIFIERS}mutual\s*$")
END_RE = re.compile(rf"^end(?:\s+({IDENT}))?\s*$")
PROP_RE = re.compile(rf"^{MODIFIERS}(theorem|lemma)\s+({IDENT})")
PRINT_AXIOMS_RE = re.compile(rf"^#print\s+axioms\s+({IDENT})\s*$")

REPORT_RE = re.compile(
    r"'(?P<name>(?:[^\s«»]|«[^»]*»)+?)'\s+"
    r"(?:depends\s+on\s+axioms:\s*\[(?P<axioms>[^\[\]]*)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)(?=\s|$)"
)


def strip_lean_comments(src: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments, preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    while i < n:
        if block_depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block_depth += 1
            i += 2
            continue
        if block_depth > 0 and src[i : i + 2] == "-/":
            block_depth -= 1
            i += 2
            continue
        if block_depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if src[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                ch = src[i]
                if ch == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                out.append(ch if ch == "\n" else " ")
                i += 1
                if ch == '"':
                    break
            continue
        out.append(src[i])
        i += 1
    if block_depth != 0:
        raise ValueError("unclosed `/- ... -/` block comment in Lean source")
    return "".join(out)


def lean_source_files() -> list[Path]:
    files: list[Path] = []
    for root_name in ("ArithmeticJets", "Achievements"):
        root_file = ROOT / f"{root_name}.lean"
        if root_file.is_file():
            files.append(root_file)
        pkg_dir = ROOT / root_name
        if pkg_dir.is_dir():
            files.extend(sorted(pkg_dir.rglob("*.lean")))
    if not files:
        raise FileNotFoundError(f"no Lean library sources found under {ROOT}")
    return files


def split_qual_name(name: str) -> list[str]:
    """Split a qualified Lean name on dots outside `«...»` guillemets."""
    parts: list[str] = []
    cur: list[str] = []
    in_guil = False
    for ch in name:
        if ch == "«":
            in_guil = True
            cur.append(ch)
        elif ch == "»":
            in_guil = False
            cur.append(ch)
        elif ch == "." and not in_guil:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append("".join(cur))
    return parts


def discover_propositions(files: list[Path]) -> list[tuple[str, str, Path, int]]:
    """Return `(kind, full_name, path, line_no)` for every theorem/lemma across `files`."""
    discovered: list[tuple[str, str, Path, int]] = []
    for path in files:
        clean = strip_lean_comments(path.read_text(encoding="utf-8"))
        scopes: list[tuple[str, str]] = []
        for line_no, raw_line in enumerate(clean.splitlines(), 1):
            s = raw_line.strip()
            if not s:
                continue
            m_ns = NS_RE.match(s)
            if m_ns:
                for seg in split_qual_name(m_ns.group(1)):
                    scopes.append(("namespace", seg))
                continue
            m_sec = SEC_RE.match(s)
            if m_sec:
                scopes.append(("section", m_sec.group(1) or ""))
                continue
            if MUTUAL_RE.match(s):
                scopes.append(("mutual", ""))
                continue
            m_end = END_RE.match(s)
            if m_end:
                target = m_end.group(1)
                if not target:
                    if scopes:
                        scopes.pop()
                else:
                    for _ in split_qual_name(target):
                        if scopes:
                            scopes.pop()
                continue
            m_prop = PROP_RE.match(s)
            if m_prop:
                kind, raw_name = m_prop.group(1), m_prop.group(2)
                ns_parts = [seg for sc_kind, seg in scopes if sc_kind == "namespace"]
                full_name = ".".join([*ns_parts, raw_name]) if ns_parts else raw_name
                discovered.append((kind, full_name, path, line_no))
    return discovered


def parse_audit_lean(path: Path) -> list[str]:
    if not path.is_file():
        raise FileNotFoundError(f"missing audit file: {path}")
    clean = strip_lean_comments(path.read_text(encoding="utf-8"))
    audited: list[str] = []
    for line_no, raw_line in enumerate(clean.splitlines(), 1):
        s = raw_line.strip()
        if not s or s.startswith("import ") or s.startswith("open "):
            continue
        m = PRINT_AXIOMS_RE.match(s)
        if not m:
            raise ValueError(
                f"unexpected statement in {path.relative_to(ROOT)}:{line_no}: {raw_line!r}"
            )
        audited.append(m.group(1))
    return audited


def parse_axiom_reports(text: str) -> list[tuple[str, list[str]]]:
    """Consume every character of `#print axioms` output; stray diagnostics fail."""
    reports: list[tuple[str, list[str]]] = []
    pos = 0
    n = len(text)
    while pos < n:
        if text[pos].isspace():
            pos += 1
            continue
        m = REPORT_RE.match(text, pos)
        if m is None:
            line = text.count("\n", 0, pos) + 1
            snippet = text[pos : pos + 100]
            raise ValueError(f"unexpected or malformed output at line {line}: {snippet!r}")
        raw_ax = m.group("axioms")
        axioms = (
            []
            if raw_ax is None or not raw_ax.strip()
            else [a.strip() for a in raw_ax.split(",")]
        )
        if any(not a or any(c.isspace() for c in a) for a in axioms):
            raise ValueError(f"malformed axiom list for {m.group('name')!r}")
        reports.append((m.group("name"), axioms))
        pos = m.end()
    if not reports:
        raise ValueError("empty axiom report (0 declarations parsed)")
    return reports


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "report",
        nargs="?",
        default="-",
        help="Path to `#print axioms` output file (default: read from stdin)",
    )
    args = parser.parse_args(argv)

    files = lean_source_files()
    discovered = discover_propositions(files)
    if not discovered:
        print("ERROR: discovered 0 theorems/lemmas in Lean sources.", file=sys.stderr)
        return 1

    n_theorems = sum(1 for k, _, _, _ in discovered if k == "theorem")
    n_lemmas = sum(1 for k, _, _, _ in discovered if k == "lemma")
    source_map: dict[str, tuple[str, Path, int]] = {}
    for kind, full_name, path, line_no in discovered:
        source_map[full_name] = (kind, path, line_no)

    audited_in_script = parse_audit_lean(AUDIT_LEAN)
    audited_script_set = set(audited_in_script)

    errors: list[str] = []

    if len(audited_in_script) != len(audited_script_set):
        seen: set[str] = set()
        dups = sorted({x for x in audited_in_script if x in seen or seen.add(x)})
        errors.append(f"Duplicate `#print axioms` entries in scripts/AuditAxioms.lean: {dups}")

    missing_from_script = sorted(set(source_map) - audited_script_set)
    for name in missing_from_script:
        kind, path, line_no = source_map[name]
        rel = path.relative_to(ROOT)
        errors.append(
            f"UNAUDITED {kind} `{name}` ({rel}:{line_no}) is missing from scripts/AuditAxioms.lean"
        )

    extra_in_script = sorted(audited_script_set - set(source_map))
    for name in extra_in_script:
        errors.append(
            f"STALE entry `{name}` in scripts/AuditAxioms.lean not found as theorem/lemma in source"
        )

    if args.report == "-":
        report_text = sys.stdin.read()
    else:
        report_path = Path(args.report)
        if not report_path.is_file():
            print(f"ERROR: axiom report file not found: {report_path}", file=sys.stderr)
            return 1
        report_text = report_path.read_text(encoding="utf-8")

    try:
        reports = parse_axiom_reports(report_text)
    except ValueError as exc:
        print(f"ERROR: invalid `#print axioms` output: {exc}", file=sys.stderr)
        return 1

    reported_map: dict[str, list[str]] = {}
    for name, axioms in reports:
        reported_map[name] = axioms

    missing_from_output = sorted(set(source_map) - set(reported_map))
    for name in missing_from_output:
        kind, path, line_no = source_map[name]
        rel = path.relative_to(ROOT)
        errors.append(
            f"MISSING from Lean `#print axioms` output: {kind} `{name}` ({rel}:{line_no})"
        )

    for name, axioms in reports:
        for ax in axioms:
            if ax not in ALLOWED_AXIOMS:
                tag = "BANNED KERNEL AXIOM" if ax in EXPLICIT_BANNED else "CUSTOM/DISALLOWED AXIOM"
                errors.append(f"{tag} `{ax}` used by `{name}`")

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    used_axioms = sorted({ax for _, axs in reports for ax in axs})
    print(
        f"OK: audited all {len(source_map)} propositions "
        f"({n_theorems} theorems + {n_lemmas} lemmas) across {len(files)} Lean file(s); "
        f"axioms used: {used_axioms} <= {sorted(ALLOWED_AXIOMS)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
