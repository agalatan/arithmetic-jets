# Arithmetic Jet Theory, in Lean 4

This repository is the machine-verified Lean 4 formalization and research workspace for **Arithmetic Jet Theory** ([`ArithmeticJetTheory.pdf`](ArithmeticJetTheory.pdf) · [`ArithmeticJetTheory.tex`](ArithmeticJetTheory.tex)).

In [`ArithmeticJets.lean`](ArithmeticJets.lean) (2,350 lines, 64 theorems and 29 lemmas), it proves in Lean 4 (`v4.36.0`) with Mathlib (`v4.36.0`) and **without unproved hypotheses, custom axioms, `sorry`, `decide`, or `native_decide`** ([what is trusted](#what-the-computer-checks-and-what-is-trusted)):

- **Universal non-additive Wronskian laws & three-site interpolation criterion:** For any map $D : R \to R$ satisfying `IsJet core D` ($D(0) = 0$ and $\mathrm{core}(x - y) \mid (D(x) - D(y))$, assuming neither additivity nor a Leibniz rule) and $a + b = c$, each branch core divides $W(D; a, c) = c D(a) - a D(c)$, their product divides $W(D; a, c)$ under `IsCoprime` or `DecompositionMonoid` + `IsRelPrime`, and compatible three-site data admit polynomial interpolation in $R[X]$ if and only if $abc \mid (cu - av)$ (`wronskian_dvd_branches`, `wronskian_dvd_of_isJet`, `defect_iff`, `three_site_poly_interp_iff`), failing in depth $1$ on $\mathbb{Q}[X^2, X^3]$ (`cusp_compatible_not_interpolable`).
- **Buium $p$-derivations, Mason–Stothers $abc$, & Polynomial FLT:** Global `divRadical` $1$-jet membership of $\delta_p(x) = (x - x^p)/p$ on $\mathbb{Z}$ (`buiumDeriv_isJet`), sharp three-site Bézout minimax error $\lvert cu - av \rvert / (2c)$ (`affine_minimax`), and self-contained Mason–Stothers $abc$ and Polynomial Fermat's Last Theorem ($n \ge 3$) over characteristic $0$ fields deduced directly from `IsJet` (`mason_stothers`, `polynomial_flt`).
- **Non-collapsing mixed-characteristic flow legs:** Bijectivity of Frobenius on $`(\mathbb{Z}/p\mathbb{Z})[Q^{\mathbb{Q}_{\ge 0}}]`$ (`frobenius_bijective_mod_p`) paired with $\mathbb{Z}$-torsion-free freeness of $`\mathbb{Z}[Q^{\mathbb{Q}_{\ge 0}}]/(Q^1 - p)`$, strict non-collapse $I_p^m \ne I_p^{m+1}$ for all $m$ (`legIdeal_pow_ne_succ`), primality (`polyLegIdeal_isPrime`), and exact two-leg scalar intersection $(Q^{v q_0} - p, Q^{u q_0} - p) \cap \mathbb{Z} = (p(p^{u-v} - 1))$ (`two_leg_scalar_intersection_iff`).
- **Global $\mathbb{Z}$ localized de Weger certificates & optimality on $2 + 3^{10}\cdot 109 = 23^5$:** Exact cap $(10, 5)$ minimax optimum $\frac{11\cdot 3^9}{23}$ (`deWegerLocJet_affine_error`, `deWeger_cap10_5_minimax_lower`) and infinite-cap $\{3, 23\}$ minimax optimum $\frac{334748833}{138}$ (`deWegerTwoPrimeJet_affine_error`, `deWeger_two_prime_chord_lower`).
- **Characteristic $p$ spectral collapse, flag-truncated supermodular Wronskians, & Dedekind/Chebyshev LCM decoders:** Mod $p$ period unit collapse of $(X^{p^k} - 1) = (X - 1)^{p^k}$ (`int_poly_natDegree_eq_zero_of_mod_p_period`), the $n$-dimensional flag-truncated supermodular rearrangement bound $\sum_i \min(k_i, e_i) \le \sum_i \min(n - i, e_i)$ (`flag_truncated_rearrangement_le`), power-weighted LCM summation by parts and RH base cases (`weighted_log_lcm`, `lcm_rh_base_cases`, `weighted_log_lcm_seven`), and three-sample divided-slope affine-drift annihilation (`squareJump_affine`, `three_layer_stable_recovery`).

---

## Main Formalized Theorems

| Section in `ArithmeticJets.lean` | Mathematical Statement | Key Lean Declarations | Manuscript Ref. |
|---|---|---|---|
| **1. `AbstractJet`** | Three-branch & product Wronskian divisibility without additivity; $\mathrm{Ext}^1$ three-site defect & quadratic Newton interpolation iff $abc \mid (cu - av)$ | `IsJet`, `wronskian_dvd_branches`, `wronskian_dvd_of_isCoprime`, `wronskian_dvd_of_isJet`, `poly_wronskian_dvd`, `defect_iff`, `interpolate_iff`, `three_site_poly_interp_iff` | §2, Thm. 2.2(a)–(b) |
| **2. `DepthOneCounterexample`** | Pairwise `IsRelPrime` triple $(X^2, X^3, X^2 + X^3)$ in $\mathbb{Q}[X^2, X^3]$ with compatible data $(X^6, 0)$ violating product divisibility and $R[T]$-interpolation | `CuspRing`, `cusp_pairwise_isRelPrime`, `cusp_relPrime_not_mul_dvd`, `cusp_compatible_not_interpolable` | §2, Thm. 2.2(c) |
| **3. `BuiumJet` & `BezoutMinimax`** | $\delta_p(x) = (x - x^p)/p \in \mathcal{J}^1(\mathbb{Z})$; sharp 3-node affine minimax attainment $\frac{\lvert cu - av \rvert}{2c}$ and de Weger 3-node bound $\frac{19683}{46}$ | `buiumDeriv_jet_self`, `buiumDeriv_jet_ne`, `buiumDeriv_isJet`, `integer_wronskian`, `exists_optimal_jet_on_triple`, `integer_triple_attainment`, `affine_minimax`, `de_weger_jet_cert` | §2, Prop. 2.3; §3, Thm. 3.1(b)–(c) |
| **4. `FunctionFieldAbc`** | $\frac{d}{dt}$ satisfies `IsJet`; full Mason–Stothers $\max(\deg a, \deg b, \deg c) + 1 \le \deg\mathrm{rad}(abc)$ and self-contained Polynomial FLT ($n \ge 3$) | `derivative_isJet`, `mason_stothers`, `polynomial_flt` | §9, Thm. 9.1 |
| **5. `MixedCharNonCollapse`** | Perfection of $`\mathbb{F}_p[Q^{\mathbb{Q}_{\ge 0}}]`$; free $\mathbb{Z}$-torsion-free quotient by $I_p = (Q^1 - p)$; $I_p^m \ne I_p^{m+1}$; primality; two-leg intersection $(p(p^{u-v} - 1))$ | `frobenius_surjective_mod_p`, `frobenius_bijective_mod_p`, `mem_legIdeal_iff_modLeg_eq_zero`, `legIdeal_quotient_torsionFree`, `legElem_pow_mul_mem_pow_succ_iff`, `legIdeal_pow_ne_succ`, `legIdeal_ne_sq`, `polyLegIdeal_isPrime`, `two_leg_scalar_intersection_iff` | §1, Thm. 1.1 |
| **6. `LocalizedMinimax`** | Global $\mathbb{Z}$ cap $(10, 5)$ witness & Dirichlet circle lower bound $\frac{11\cdot 3^9}{23}$; infinite-cap $\{3, 23\}$ witness & 3-site chord lower bound $\frac{334748833}{138}$ | `deWegerLocJet`, `deWegerLocJet_affine_error`, `slope_forces_period`, `deWeger_cap10_5_minimax_lower`, `deWegerTwoPrimeJet`, `deWegerTwoPrimeJet_affine_error`, `deWeger_two_prime_chord_lower` | §3, Thm. 3.1(c) |
| **7. `CharacteristicPRecurrenceCollapse`** | $(X^{p^k} - 1) = (X - 1)^{p^k}$ over $`\mathbb{F}_p`$; any divisor $B$ with $B(1) \ne 0$ is a unit; mod $p$ period forces $`\deg_{\mathbb{Z}} B = 0`$ | `X_pow_char_pow_sub_one`, `isUnit_of_dvd_X_pow_char_pow_sub_one`, `dvd_X_sub_one_pow_of_dvd_mul_and_period`, `int_poly_natDegree_eq_zero_of_mod_p_period` | §4, Thms. 4.1–4.2 |
| **8. `FlagTruncatedSupermodularity`** | Supermodularity of $\min$ and permutation rearrangement $\sum_{i=0}^{n-1} \min(k_i, e_i) \le \sum_{i=0}^{n-1} \min(n - 1 - i, e_i) \le \text{Cartan untruncated}$ | `min_supermodular`, `flag_truncated_rearrangement_le`, `flag_truncated_le_cartan_untruncated` | §8, Thm. 8.1(a) |
| **9. `DedekindLcmAndSlopeRecovery`** | Power-weighted summation by parts for $\log\mathrm{lcm}(1,\ldots,j)$; RH base cases $1 \le t \le 4$ & exact $t = 7$ evaluation; 3-sample divided-slope decoder & $\ell^1$ noise norm $\frac{8q}{4q^2 - 1}$ | `power_weighted_sum`, `square_weighted_sum`, `weighted_log_lcm`, `lcm_rh_base_cases`, `weighted_log_lcm_seven`, `squareJump_ramp`, `squareJump_affine`, `squareJump_l1_norm`, `three_error`, `three_layer_stable_recovery` | §6, Thms. 6.1(b), 6.3 |

---

## Constants & Thresholds

| Domain | Quantity / Regime | Exact Expression or Certified Value | Verification |
|---|---|---|---|
| **De Weger Minimax** ($2 + 3^{10}\cdot 109 = 23^5$, $W = 3^9\cdot 23^4$) | Level 1: 3-node $\{0, 2, 23^5\}$ on $\mathcal{J}^1(\mathbb{Z})$ | $\frac{19683}{46} \approx 427.8913$ | Lean: `de_weger_jet_cert` |
| **De Weger Minimax** | Level 2: $\{3, 23\}$-localized, caps $(10, 5)$ on $\mathbb{Z}$ | $\frac{11 \cdot 3^9}{23} = \frac{216513}{23} \approx 9413.6087$ | Lean: `deWegerLocJet_affine_error`, `deWeger_cap10_5_minimax_lower` |
| **De Weger Minimax** | Level 3: $\{3, 23\}$-localized, infinite caps on $\mathbb{Z}$ | $\frac{334748833}{138} \approx 2425716.1812$ | Lean: `deWegerTwoPrimeJet_affine_error`, `deWeger_two_prime_chord_lower` |
| **De Weger Minimax** | Level 4: Unlocalized global $\mathcal{J}^1(\mathbb{Z})$ (forced $\deg = 109$) | $\mathcal{E} \in (5.63770, 5.63774) \times 10^{505}$ (witness $5.63773357 \times 10^{505}$) | `scripts/verify_certificates.py` (§3, Thm. 3.1(c)) |
| **Polynomial Rigidity** | Infinite Mahler threshold over $`\mathcal{O}_K`$ (order $m = k - 1$) | $`\limsup_{n\to\infty} \frac{\log(1 + \lVert f(n) \rVert_{\mathcal{O}_K})}{n^{1/k}} < \frac{1}{[K : \mathbb{Q}]}`$ (sharp) | `ArithmeticJetTheory.pdf` (§4, Thm. 4.1(a)) |
| **Polynomial Rigidity** | Near-critical variational constant $C_\ast(k) = \min_{x>1}\Big(2x + \frac{8x}{k(x^2-1)}\Big)$ | $C_\ast(2) = \sqrt{22 + 10\sqrt{5}} \approx 6.66038135$, $C_\ast(4) = 3\sqrt{3} \approx 5.19615242$ | `scripts/verify_certificates.py` (§4, Thm. 4.1(b)) |
| **Polynomial Rigidity** | Finite $2\times 2$ split-block matrix recurrence ($a = 2$, $\alpha = \frac{1}{2}$) | $\lambda_{\mathrm{mat}}(2) = \sup_{2/3 < s < 1} \frac{V_2(s)}{\sqrt{1+s}} \approx 0.48321380 > \lambda_- = \frac{\sqrt{2}}{3} \approx 0.47140452$ | `scripts/verify_certificates.py` (§4, Thm. 4.2(c)) |
| **Polynomial Rigidity** | Optimal inward site-insertion log step-modulus on $\{0,\ldots,N\}$ | $\kappa_{m+1} = \left(\frac{2}{3}\right)^{1/(m+1)}$; subsequence gap threshold $(X_r \log X_r)^{m+1}$ | `ArithmeticJetTheory.pdf` (§3, Thm. 3.1(a); §4, Thm. 4.3) |
| **Flag-Truncated Wronskian** | Cauchy–Mirimanoff curves $\gamma_{d, N}$ in $\mathbb{P}^2$ (odd $d \ge 3, N \ge 1$) | Exact equality $\mathcal{K}(\gamma_{d,N}) = dN = N_{\mathrm{flag}}^{(2)} - 6$; Cartan slack $\ge 2N$ ($d \ge 5, d \ne 7$) | Lean: `flag_truncated_rearrangement_le`; §8, Thm. 8.1(b) |
| **Dedekind & LCM Spectra** | $\mathbb{Q}(\sqrt{101})$ unimodular basis oscillation ratio ($w_d / m_r \in [1.8, 2.0]$) | $\frac{1 + 2e^{-1}}{1 + \sum_{k=1}^\infty (2k+3)^2 e^{-5k}} \approx 1.48266969 > 1.48$ | `scripts/verify_certificates.py` (§5, Thm. 5.1(c)(ii)) |
| **Dedekind & LCM Spectra** | Shifted RH LCM threshold & unconditional oscillations ($a \ge 1$) | $c_{\mathrm{RH}} = 2(2 + \gamma_{\mathrm{E}} - \log 4\pi) \approx 0.09238284$; $W(\log 7) \approx +0.04238522$; $W(0) \approx -0.09129499$ | Lean: `lcm_rh_base_cases`, `weighted_log_lcm_seven`; `scripts/verify_certificates.py` |
| **Padé–Chudnovsky ($\sqrt[3]{2}$)** | Content density $b_\ast$ & asymptotic irrationality exponent $\kappa(b_\ast)$ | $b_\ast = \frac{3}{2}\log 3 - \frac{\pi}{2\sqrt{3}} \approx 0.74101875$; $\kappa(0) \approx 2.94709 < 2.948$; $\kappa(b_\ast) \approx 2.42971 < 2.430$ | `scripts/verify_certificates.py` (§9, Thm. 9.2) |

---

## Theory Roadmap (Next Formalization Targets)

[`ArithmeticJetTheory.pdf`](ArithmeticJetTheory.pdf) establishes the full analytic, Arakelov-geometric, and Diophantine theory built atop the algebraic kernel in [`ArithmeticJets.lean`](ArithmeticJets.lean). The next Lean 4 modules queued for `ArithmeticJets/` are:

1. **Hankel Finite Polynomial Rigidity & Matrix Recurrences (`0.4832` threshold, §4):** Formalizing Stieltjes summation of Chebyshev $\vartheta$-profiles, the Hasse–Schmidt trinomial dead-zone barrier above $\deg P > N/2$, the $2\times 2$ split-block matrix recurrence crossing $\lambda_- = \frac{\sqrt{2}}{3}$ to $\lambda_{\mathrm{mat}}(2) \approx 0.48321380$, and the $(X_r \log X_r)^{m+1}$ subsequence gap phase transition (Theorems 4.2–4.3).
2. **Arakelov Bost–Harder–Narasimhan Jet Slopes (`-log T_j`, §6.1):** Formalizing the filtered projective $`\mathcal{O}_K`$-module $`\overline{\mathcal{P}_{\le 2d}}`$, identifying $-\log T_j$ (box metric) and $-\log U_j$ (Chebyshev–Minkowski Hermitian metric) as its successive Bost–Harder–Narasimhan slopes, and proving the Harder–Narasimhan polygon count $`\log C_{\mathcal{L}}(N, H) = n\sum_{j=1}^{2d}(\log H + \hat{\mu}_j)_+ + O_K(1)`$ and Minkowski theta factorization (Theorem 6.1(a)).
3. **Carlson–Griffiths Pluricanonical Capacity (`O(1)` uniformity, §7):** Formalizing the log-singular Poincaré weight $`\prod_{i=1}^r (1 - \log\lVert s_i \rVert_{D_i, v})^{-2}`$ on $`X_v(\mathbb{C}) \setminus D_v(\mathbb{C})`$, proving exact $`H^0(X_v, m(K_X + D))`$ pole alignment and uniform $O(1)$ archimedean evaluation across punctures to recover $`\mathcal{K}^{\mathrm{CG}}(X, D; P) = h_{K_X + D}(P) + O(1)`$ with zero $-\frac{1}{2}\log\log c$ loss (Theorem 7.2).
4. **Sparse Dedekind Zeta Zero-Detection & All $a \ge 1$ Ideal-LCM ERH Equivalences (§§5–6):** Coupling Mathlib's Mellin/Laplace analysis and Landau's theorem for non-negative Dirichlet integrals with `weighted_log_lcm` and `lcm_rh_base_cases` to formalize the natural boundary $\Re s = 0$ of mixed jet zeta series, the all $a \ge 1$ ideal-LCM equivalence for $\mathrm{ERH}(\zeta_K)$, and the $\mathbb{Q}(\sqrt{101})$ unimodular basis non-convergence theorem (Theorems 5.1 and 6.3).

---

## What the Computer Checks and What Is Trusted

Every push (across `main`, `master`, and all feature branches) and every pull request runs a single, deterministic verification job in [`.github/workflows/lean.yml`](.github/workflows/lean.yml):

- **The Lean 4 kernel (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`)** type-checks every definition, lemma, and theorem in `ArithmeticJets.lean` with `lake build --wfail` (warnings treated as errors).
- **Zero compiler-trust or proof-bypass tokens.** [`scripts/check_forbidden.py`](scripts/check_forbidden.py) strips Lean line and nested block comments and rejects `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `native_decide`, `decide`, `debug.skipKernelTC`, and `Task.spawn` anywhere in `ArithmeticJets.lean` or `ArithmeticJets/**/*.lean`, and enforces Mathlib's 100-character line limit. Because both `decide` and `native_decide` are banned, no theorem relies on `Lean.ofReduceBool` or `Lean.trustCompiler`.
- **Dynamic 100%-coverage kernel axiom audit.** [`scripts/check_axioms.py`](scripts/check_axioms.py) parses all Lean library sources to discover every `theorem` and `lemma` declaration dynamically (currently 93 = 64 theorems + 29 lemmas), fails if any declaration is omitted from [`scripts/AuditAxioms.lean`](scripts/AuditAxioms.lean), and checks the output of `lake env lean scripts/AuditAxioms.lean` to guarantee that every proved proposition depends **only** on subsets of `{propext, Classical.choice, Quot.sound}`.
- **Manuscript–Lean declaration sync, GitHub Markdown/MathJax lint, & standalone certificates.** [`scripts/check_tex_sync.py`](scripts/check_tex_sync.py) checks that all 56 internal `\lean{...}` references in [`ArithmeticJetTheory.tex`](ArithmeticJetTheory.tex) match live declarations in `ArithmeticJets.lean` (alongside an explicit 18-entry allowlist for external Mathlib predicates and Alpöge `statements_only` comparison identifiers). [`scripts/check_readme.py`](scripts/check_readme.py) validates GitHub Flavored Markdown and MathJax compatibility across `README.md`. [`scripts/verify_certificates.py`](scripts/verify_certificates.py) independently reconstructs and verifies all 8 numerical and algebraic certificates from first principles using pure Python exact arithmetic, and `pdflatex` compiles `ArithmeticJetTheory.tex` cleanly with `-halt-on-error`.

---

## Reproducing Locally

Install [`elan`](https://github.com/leanprover/elan), then from the repository root:

```bash
# 1. Fetch precompiled Mathlib v4.36.0 oleans and build with warnings-as-errors
lake exe cache get
lake build --wfail

# 2. Enforce source hygiene and GitHub README MathJax compatibility
python3 scripts/check_forbidden.py
python3 scripts/check_readme.py

# 3. Audit kernel axioms across all 93 propositions (64 theorems + 29 lemmas)
lake env lean scripts/AuditAxioms.lean | tee axioms.txt
python3 scripts/check_axioms.py axioms.txt

# 4. Verify TeX-to-Lean declaration sync and standalone numerical certificates
python3 scripts/check_tex_sync.py
python3 scripts/verify_certificates.py

# 5. Recompile the LaTeX manuscript cleanly from source
mkdir -p /tmp/texbuild
pdflatex -interaction=nonstopmode -halt-on-error -output-directory /tmp/texbuild ArithmeticJetTheory.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory /tmp/texbuild ArithmeticJetTheory.tex
```
