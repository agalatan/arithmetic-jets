#!/usr/bin/env python3
"""GitHub Flavored Markdown & MathJax compatibility gate for repository Markdown docs.

Validates `README.md` and `docs/ACHIEVEMENTS.md` (or explicit Markdown file paths passed
on the command line) against GitHub's GFM + MathJax pipeline:
1. Every LaTeX control sequence `\\macro` inside inline (`$...$`, ``$`...`$``) or display
   (`$$...$$`) math must belong to `ALLOWED_GITHUB_MATHJAX_MACROS` (explicitly rejecting
   disallowed macros such as `\\operatorname`).
2. Inline `$...$` delimiters must obey GitHub's flanking rules (no preceding `-` or word
   character as in `characteristic-$0$` or `all-$\\mathbb{Z}$`, no trailing word character,
   and no leading/trailing spaces inside `$...$`).
3. Markdown table rows must have uniform column counts and zero raw `|` or `\\|` inside
   table math (use `\\mid`, `\\lvert`/`\\rvert`, or `\\lVert`/`\\rVert`).
4. Plain `$...$` spans on the same line must not contain multiple CommonMark-flanking `_`
   or `*` delimiters (such as `}_` + `_{` or `*`), which GFM parses as `<em>` before math
   unless wrapped in ``$`...`$``.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

ALLOWED_GITHUB_MATHJAX_MACROS = frozenset(
    {
        # Fonts & text
        r"\mathbb",
        r"\mathcal",
        r"\mathfrak",
        r"\mathbf",
        r"\mathrm",
        r"\mathit",
        r"\mathsf",
        r"\mathtt",
        r"\text",
        # Fractions, roots, accents
        r"\frac",
        r"\binom",
        r"\sqrt",
        r"\overline",
        r"\underline",
        r"\hat",
        r"\tilde",
        r"\widetilde",
        r"\bar",
        r"\vec",
        # Delimiters & sizing
        r"\left",
        r"\right",
        r"\big",
        r"\Big",
        r"\bigg",
        r"\Bigg",
        r"\bigl",
        r"\bigr",
        r"\Bigl",
        r"\Bigr",
        r"\begin",
        r"\end",
        r"\not",
        r"\lvert",
        r"\rvert",
        r"\lVert",
        r"\rVert",
        r"\langle",
        r"\rangle",
        r"\lfloor",
        r"\rfloor",
        r"\lceil",
        r"\rceil",
        # Standard operators & limits
        r"\sum",
        r"\prod",
        r"\int",
        r"\lim",
        r"\limsup",
        r"\liminf",
        r"\sup",
        r"\inf",
        r"\max",
        r"\min",
        r"\log",
        r"\ln",
        r"\exp",
        r"\sin",
        r"\cos",
        r"\tan",
        r"\deg",
        r"\det",
        r"\dim",
        r"\gcd",
        r"\hom",
        r"\ker",
        # Relations & binary operators
        r"\le",
        r"\leq",
        r"\ge",
        r"\geq",
        r"\ne",
        r"\neq",
        r"\approx",
        r"\equiv",
        r"\sim",
        r"\simeq",
        r"\cong",
        r"\asymp",
        r"\ll",
        r"\gg",
        r"\in",
        r"\notin",
        r"\subset",
        r"\subseteq",
        r"\supset",
        r"\supseteq",
        r"\cap",
        r"\cup",
        r"\setminus",
        r"\mid",
        r"\nmid",
        r"\cdot",
        r"\times",
        r"\oplus",
        r"\otimes",
        r"\pm",
        r"\mp",
        r"\ast",
        r"\dagger",
        r"\to",
        r"\mapsto",
        r"\implies",
        r"\iff",
        # Greek & miscellaneous symbols
        r"\alpha",
        r"\beta",
        r"\gamma",
        r"\delta",
        r"\epsilon",
        r"\varepsilon",
        r"\zeta",
        r"\eta",
        r"\theta",
        r"\vartheta",
        r"\iota",
        r"\kappa",
        r"\lambda",
        r"\mu",
        r"\nu",
        r"\xi",
        r"\pi",
        r"\rho",
        r"\sigma",
        r"\tau",
        r"\phi",
        r"\varphi",
        r"\chi",
        r"\psi",
        r"\omega",
        r"\Delta",
        r"\Gamma",
        r"\Lambda",
        r"\Omega",
        r"\Phi",
        r"\Pi",
        r"\Psi",
        r"\Sigma",
        r"\Theta",
        r"\aleph",
        r"\ell",
        r"\Re",
        r"\Im",
        r"\infty",
        r"\partial",
        r"\forall",
        r"\exists",
        r"\neg",
        r"\land",
        r"\lor",
        r"\ldots",
        r"\cdots",
        r"\dots",
        r"\quad",
        r"\qquad",
    }
)

DOLLAR_BACKTICK_RE = re.compile(r"\$`([^`]+)`\$")
INLINE_DOLLAR_RE = re.compile(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)")
MACRO_RE = re.compile(r"\\[A-Za-z]+")


def check_macros(label: str, body: str, line_no: int, errors: list[str]) -> None:
    for macro in MACRO_RE.findall(body):
        if macro not in ALLOWED_GITHUB_MATHJAX_MACROS:
            errors.append(
                f"{label}:{line_no}: macro `{macro}` in `{body}` is not in "
                f"ALLOWED_GITHUB_MATHJAX_MACROS (GitHub blocks macros like \\operatorname)"
            )


def check_markdown_file(md_path: Path) -> tuple[int, int, list[str]]:
    rel = str(md_path.relative_to(ROOT)) if md_path.is_relative_to(ROOT) else str(md_path)
    lines = md_path.read_text(encoding="utf-8").splitlines()
    errors: list[str] = []
    in_fence = False
    in_math_fence = False
    in_display_math = False
    table_cols: int | None = None
    math_span_count = 0

    for line_no, raw in enumerate(lines, 1):
        stripped = raw.strip()
        if stripped.startswith("```"):
            if not in_fence and not in_math_fence:
                if stripped == "```math":
                    in_math_fence = True
                    math_span_count += 1
                else:
                    in_fence = True
            elif in_math_fence:
                in_math_fence = False
            else:
                in_fence = False
            table_cols = None
            continue
        if in_math_fence:
            check_macros(rel, raw, line_no, errors)
            continue
        if in_fence:
            continue

        if stripped.startswith("$$"):
            if not raw.startswith("$$"):
                errors.append(
                    f"{rel}:{line_no}: indented `$$` inside lists is not parsed as display math on GitHub; "
                    f"use a fenced ```math block instead"
                )
            if stripped == "$$":
                in_display_math = not in_display_math
                if not in_display_math:
                    math_span_count += 1
                continue
            if stripped.endswith("$$") and len(stripped) > 4:
                math_span_count += 1
                check_macros(rel, stripped[2:-2], line_no, errors)
                continue

        if in_display_math:
            check_macros(rel, raw, line_no, errors)
            continue

        is_table = stripped.startswith("|") and stripped.endswith("|")
        for m_bt in DOLLAR_BACKTICK_RE.finditer(raw):
            math_span_count += 1
            body = m_bt.group(1)
            check_macros(rel, body, line_no, errors)
            if is_table and "|" in body:
                errors.append(
                    f"{rel}:{line_no}: raw `|` inside table math `$`{body}`$`; "
                    f"use \\mid, \\lvert/\\rvert, or \\lVert/\\rVert"
                )

        without_bt_math = DOLLAR_BACKTICK_RE.sub(lambda m: "M" * len(m.group(0)), raw)
        masked = re.sub(r"`[^`]*`", lambda m: "C" * len(m.group(0)), without_bt_math)

        if is_table:
            cols = len(re.split(r"(?<!\\)\|", masked.strip())) - 2
            if table_cols is None:
                table_cols = cols
            elif cols != table_cols:
                errors.append(
                    f"{rel}:{line_no}: broken Markdown table row ({cols} columns vs header {table_cols})"
                )
        else:
            table_cols = None

        dollar_positions = [
            idx
            for idx, ch in enumerate(masked)
            if ch == "$" and (idx == 0 or masked[idx - 1] != "\\")
        ]
        if len(dollar_positions) % 2 != 0:
            errors.append(f"{rel}:{line_no}: unbalanced `$` math delimiter")
            continue

        spans = list(INLINE_DOLLAR_RE.finditer(masked))
        math_span_count += len(spans)

        flanking_underscore_spans = 0
        for m in spans:
            s, e = m.start(), m.end()
            body = raw[s + 1 : e - 1]
            prev_ch = masked[s - 1] if s > 0 else " "
            next_ch = masked[e] if e < len(masked) else " "

            if prev_ch not in (" ", "\t", "(", "[", "|", ">"):
                errors.append(
                    f"{rel}:{line_no}: invalid character `{prev_ch}` before opening `$` "
                    f"in `{raw[max(0, s - 12):min(len(raw), e + 6)]}`"
                )
            if next_ch.isalnum() or next_ch == "$":
                errors.append(
                    f"{rel}:{line_no}: invalid character `{next_ch}` after closing `$` "
                    f"in `{raw[max(0, s - 4):min(len(raw), e + 12)]}`"
                )
            if body.startswith(" ") or body.endswith(" "):
                errors.append(f"{rel}:{line_no}: leading/trailing space inside `${body}$`")

            check_macros(rel, body, line_no, errors)

            if "*" in body:
                errors.append(
                    f"{rel}:{line_no}: literal `*` inside plain `${body}$`; "
                    f"use `\\ast`, `\\cdot`, or ``$`...`$``"
                )
            if is_table and "|" in body:
                errors.append(
                    f"{rel}:{line_no}: raw `|` inside table math `${body}$`; "
                    f"use \\mid, \\lvert/\\rvert, or \\lVert/\\rVert"
                )
            if re.search(r"(?:[})\]]_|_[{\[(]|\s_)", body):
                flanking_underscore_spans += 1

        if flanking_underscore_spans >= 1 and len(spans) >= 2:
            bodies = [raw[m.start() + 1 : m.end() - 1] for m in spans]
            if sum(1 for b in bodies if "_" in b) >= 2 and any(
                re.search(r"(?:[})\]]_|\s_)", b) for b in bodies
            ):
                errors.append(
                    f"{rel}:{line_no}: multiple plain `$...$` spans with `}}_` or ` _` risk GFM "
                    f"`<em>` collision across spans; wrap subscripted spans on this line in ``$`...`$``"
                )

    if in_fence or in_math_fence:
        errors.append(f"{rel}: unclosed ``` code fence at EOF")
    if in_display_math:
        errors.append(f"{rel}: unclosed `$$` display math block at EOF")

    return len(lines), math_span_count, errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", help="Markdown files to check")
    args = parser.parse_args(argv)

    if args.files:
        targets = [Path(p).resolve() for p in args.files]
    else:
        targets = [ROOT / "README.md"]
        ach = ROOT / "docs" / "ACHIEVEMENTS.md"
        if ach.is_file():
            targets.append(ach)

    all_errors: list[str] = []
    summaries: list[str] = []
    for path in targets:
        if not path.is_file():
            all_errors.append(f"missing Markdown file: {path}")
            continue
        n_lines, n_spans, errs = check_markdown_file(path)
        all_errors.extend(errs)
        rel = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
        summaries.append(f"{rel} ({n_lines} lines, {n_spans} math spans)")

    if all_errors:
        for err in all_errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    print(f"OK: GitHub Markdown & MathJax checks passed for {', '.join(summaries)}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
