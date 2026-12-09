#!/usr/bin/env python3
"""TeX-to-Lean declaration synchronization check.

Verifies that every `\\lean{...}` identifier cited in `ArithmeticJetTheory.tex` either:
1. Exists as a formal declaration (`theorem`, `lemma`, `def`, `abbrev`, `structure`,
   `class`, or `inductive`) in `ArithmeticJets.lean` / `ArithmeticJets/**/*.lean`, OR
2. Belongs to the explicit, documented allowlist of 18 external Mathlib and Alpöge
   `statements_only` specification identifiers cited in the manuscript for comparison.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys

from check_axioms import lean_source_files, split_qual_name, strip_lean_comments

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "ArithmeticJetTheory.tex"

# Explicit allowlist of the 18 external identifiers cited in ArithmeticJetTheory.tex
# for comparison with Mathlib predicates (2) and Levent Alpöge's Diophantine
# `statements_only` formalization archive (16).
EXTERNAL_ALLOWLIST: dict[str, str] = {
    # Mathlib standard library predicates cited in Theorem 2.2(a)
    "IsCoprime": "Mathlib predicate (`Mathlib.RingTheory.Coprime.Basic`)",
    "IsRelPrime": "Mathlib predicate (`Mathlib.Algebra.Divisibility.Basic`)",
    # Alpöge `statements_only` archive files cited in Abstract, §5, §7, §8
    "BombieriLangHeights.lean": "Alpöge `statements_only` archive module",
    "DedekindConjecture.lean": "Alpöge `statements_only` archive module",
    "ExtendedRiemannHypothesis.lean": "Alpöge `statements_only` archive module",
    "SharpMordellConjecture.lean": "Alpöge `statements_only` archive module",
    # Alpöge `statements_only` declarations cited in §5, §7, §8
    "C.mass": "Alpöge `SharpMordellConjecture.lean` archimedean mass field",
    "CanonicalLe": "Alpöge `SharpMordellConjecture.lean` (line 436)",
    "DedekindConjecture": "Alpöge `DedekindConjecture.lean` statement",
    "DedekindConjecture.Quotient": "Alpöge `DedekindConjecture.lean` quotient form",
    "Exceptional": "Alpöge `BombieriLangHeights.lean` exceptional locus predicate",
    "FormsLe": "Alpöge `SharpMordellConjecture.lean` (line 99)",
    "HasUnitMass": "Alpöge `SharpMordellConjecture.lean` archimedean norm constraint",
    "IsDivisorialForm": "Alpöge `BombieriLangHeights.lean` (line 156)",
    "IsLogarithmic": "Alpöge `SharpMordellConjecture.lean` non-archimedean logarithmicity",
    "LevelWith": "Alpöge `BombieriLangHeights.lean` (line 311)",
    "Site.volume": "Alpöge `BombieriLangHeights.lean` (line 195)",
    "count": "Alpöge `BombieriLangHeights.lean` truncated counting function",
}

IDENT = r"(?:«[^»]+»|[^\s:({⦃\[\]])+"
MODIFIERS = (
    r"(?:@\[[^\]]*\]\s*"
    r"|(?:private|protected|public|noncomputable|irreducible|scoped|local|unsafe|partial)\s+)*"
)
NS_RE = re.compile(rf"^{MODIFIERS}namespace\s+({IDENT})\s*$")
SEC_RE = re.compile(rf"^{MODIFIERS}section(?:\s+({IDENT}))?\s*$")
MUTUAL_RE = re.compile(rf"^{MODIFIERS}mutual\s*$")
END_RE = re.compile(rf"^end(?:\s+({IDENT}))?\s*$")
DECL_RE = re.compile(
    rf"^{MODIFIERS}(theorem|lemma|def|abbrev|structure|class|inductive)\s+({IDENT})"
)
LEAN_CITE_RE = re.compile(r"\\lean\{([^}]+)\}")


def collect_lean_declarations() -> set[str]:
    names: set[str] = set()
    for path in lean_source_files():
        clean = strip_lean_comments(path.read_text(encoding="utf-8"))
        scopes: list[tuple[str, str]] = []
        for raw_line in clean.splitlines():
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
            m_decl = DECL_RE.match(s)
            if m_decl:
                raw_name = m_decl.group(2)
                ns_parts = [seg for sc_kind, seg in scopes if sc_kind == "namespace"]
                full_name = ".".join([*ns_parts, raw_name]) if ns_parts else raw_name
                parts = split_qual_name(full_name)
                names.add(raw_name)
                for idx in range(len(parts)):
                    names.add(".".join(parts[idx:]))
    return names


def collect_tex_citations(tex_path: Path) -> dict[str, list[int]]:
    if not tex_path.is_file():
        raise FileNotFoundError(f"missing TeX manuscript: {tex_path}")
    citations: dict[str, list[int]] = {}
    for line_no, raw_line in enumerate(tex_path.read_text(encoding="utf-8").splitlines(), 1):
        # Strip unescaped TeX line comments
        code = re.sub(r"(?<!\\)%.*$", "", raw_line)
        for match in LEAN_CITE_RE.finditer(code):
            for item in match.group(1).split(","):
                token = item.strip()
                if token:
                    citations.setdefault(token, []).append(line_no)
    return citations


def main() -> int:
    decls = collect_lean_declarations()
    citations = collect_tex_citations(TEX_PATH)

    errors: list[str] = []
    internal_matched: list[str] = []
    external_matched: list[str] = []

    for token in sorted(citations):
        if token in decls:
            internal_matched.append(token)
            if token in EXTERNAL_ALLOWLIST:
                errors.append(
                    f"`{token}` exists in Lean sources AND in EXTERNAL_ALLOWLIST; "
                    f"remove it from EXTERNAL_ALLOWLIST."
                )
        elif token in EXTERNAL_ALLOWLIST:
            external_matched.append(token)
        else:
            lines = ", ".join(str(ln) for ln in citations[token])
            errors.append(
                f"unresolved \\lean{{{token}}} in ArithmeticJetTheory.tex (line(s) {lines}): "
                f"not found in ArithmeticJets.lean"
            )

    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    print(
        f"OK: verified all {len(citations)} unique \\lean{{...}} citations in ArithmeticJetTheory.tex "
        f"({len(internal_matched)} internal Lean declarations + "
        f"{len(external_matched)} allowlisted external Mathlib/Alpöge identifiers)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
