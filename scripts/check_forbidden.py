#!/usr/bin/env python3
"""Source hygiene gate for ArithmeticJets Lean files.

Scans `ArithmeticJets.lean` and any `ArithmeticJets/**/*.lean` files and fails if:
1. Any raw line exceeds 100 Unicode characters (Mathlib 100-column limit), OR
2. After stripping `--` line comments, nested `/- ... -/` block comments, and string literals,
   any Lean code contains a forbidden proof-bypass, compiler-trust, or metaprogramming token:
   `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `native_decide`,
   `decide`, `debug.skipKernelTC`, or `Task.spawn`.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
MAX_LINE_LENGTH = 100

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"(?<![\w'])sorry(?![\w'])")),
    ("admit", re.compile(r"(?<![\w'])admit(?![\w'])")),
    ("axiom", re.compile(r"(?<![\w'])axiom(?![\w'])")),
    ("unsafe", re.compile(r"(?<![\w'])unsafe(?![\w'])")),
    ("implemented_by", re.compile(r"(?<![\w'])implemented_by(?![\w'])")),
    ("@[extern", re.compile(r"@\s*\[[^\]]*(?<![\w'])extern(?![\w'])")),
    ("native_decide", re.compile(r"(?<![\w'])native_decide(?![\w'])")),
    ("decide", re.compile(r"(?<![\w'])decide(?![\w'])")),
    ("debug.skipKernelTC", re.compile(r"(?<![\w'])debug\s*\.\s*skipKernelTC(?![\w'])")),
    ("Task.spawn", re.compile(r"(?<![\w'])Task\s*\.\s*spawn(?![\w'])")),
)


def strip_comments_and_strings(src: str) -> str:
    """Replace comments and string contents with spaces while preserving line numbers."""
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
                out.append("\n" if ch == "\n" else " ")
                i += 1
                if ch == '"':
                    break
            continue
        out.append(src[i])
        i += 1
    if block_depth != 0:
        raise ValueError("unclosed `/- ... -/` block comment")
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
        raise FileNotFoundError(f"no Lean sources found under {ROOT}")
    return files


def main() -> int:
    files = lean_source_files()
    violations: list[str] = []
    total_lines = 0

    for path in files:
        rel = path.relative_to(ROOT)
        raw = path.read_text(encoding="utf-8")
        raw_lines = raw.splitlines()
        total_lines += len(raw_lines)

        for line_no, line in enumerate(raw_lines, 1):
            if len(line) > MAX_LINE_LENGTH:
                violations.append(
                    f"{rel}:{line_no}: line length {len(line)} > {MAX_LINE_LENGTH} chars"
                )

        try:
            clean = strip_comments_and_strings(raw)
        except ValueError as exc:
            violations.append(f"{rel}: {exc}")
            continue

        for line_no, code_line in enumerate(clean.splitlines(), 1):
            for label, pattern in FORBIDDEN_PATTERNS:
                if pattern.search(code_line):
                    violations.append(
                        f"{rel}:{line_no}: forbidden token `{label}` in `{raw_lines[line_no - 1].strip()}`"
                    )

    if violations:
        for v in violations:
            print(f"FAIL: {v}", file=sys.stderr)
        return 1

    print(
        f"OK: scanned {len(files)} Lean file(s) ({total_lines} lines); "
        f"0 forbidden tokens, all lines <= {MAX_LINE_LENGTH} chars."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
