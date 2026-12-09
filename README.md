# Arithmetic Jet Theory, in Lean 4

This repository is the machine-verified Lean 4 formalization, executable verification suite, and research workspace for **Arithmetic Jet Theory** ([`ArithmeticJetTheory.pdf`](ArithmeticJetTheory.pdf) · [`ArithmeticJetTheory.tex`](ArithmeticJetTheory.tex) · [`docs/ACHIEVEMENTS.md`](docs/ACHIEVEMENTS.md)).

Across [the core](ArithmeticJets.lean), [topic modules](ArithmeticJets/) and [achievements](Achievements.lean), it proves in Lean 4 (`v4.36.0`) with Mathlib (`v4.36.0`) and **without unproved hypotheses, custom axioms, `sorry`, `decide`, or `native_decide`** ([what is trusted](#what-the-computer-checks-and-what-is-trusted)):

- **Universal non-additive Wronskian laws & depth-1 vs. depth-2 interpolation phase transition:** For any map $D : R \to R$ satisfying `IsJet core D` ($D(0) = 0$ and $\mathrm{core}(x - y) \mid (D(x) - D(y))$, assuming neither additivity nor a Leibniz rule) and $a + b = c$, each branch core divides $W(D; a, c) = c D(a) - a D(c)$, their product divides $W(D; a, c)$ under `IsCoprime` or `DecompositionMonoid` + `IsRelPrime`, and compatible three-site data admit polynomial interpolation in $R[X]$ if and only if $abc \mid (cu - av)$ (`wronskian_dvd_branches`, `wronskian_dvd_of_isJet`, `defect_iff`, `three_site_poly_interp_iff`). Over depth-1 rings ($\mathbb{Z}$ and `CuspRing` $\mathbb{Q}[X^2, X^3]$), non-polynomial jets exist (`jetBinom4_isJet`, `jetBinom4_not_int_poly`, `cusp_compatible_not_interpolable`), whereas adjoining one variable to depth-2 $\mathbb{Z}[X]$ kills them (`depth2_zx_kills_nonpoly_binom4`).
- **Arakelov Bost–Harder–Narasimhan jet slopes & $\mathbb{Q}(\sqrt{101})$ unimodular basis oscillation:** Polynomial-jet transition heights $-\log T_j$ equal the successive Bost–Harder–Narasimhan Arakelov slopes of the filtered jet bundle $`\overline{\mathcal{P}_{\le 2d}}`$, telescoping to $`\hat{\deg}(\overline{\mathcal{P}_{\le k}}) - n\log V_0`$ and cancelling archimedean volumes identically between congruence species (`arakelov_slope_eq_neg_log_transition`, `arakelov_two_species_volume_cancellation`). Resolving Open Question 2 of `Jet-extensions.tex` §8.3, two unimodularly equivalent bases of $\mathbb{Q}(\sqrt{101})$ exhibit an exact $10\times$ $`\ell^\infty`$-minimum separation (`q101_basis0_min_sup_norm_one`, `q101_basis1_min_sup_norm_ten`) driving count ratios $> 1.48$ infinitely often.
- **Polynomial rigidity thresholds, Hasse–Schmidt dead-zone barrier, & variational constants:** Characteristic $p$ period collapse $(X^{p^k} - 1) = (X - 1)^{p^k}$ (`int_poly_natDegree_eq_zero_of_mod_p_period`), the $X$-stripped Hasse–Schmidt trinomial dead-zone obstruction explaining why single differentiated recurrences stall at $\deg P > N/2$ (`hasse_schmidt_trinomial_dead_zone`, `hasse_schmidt_dead_zone_nontrivial`) while $2\times 2$ split-block matrix recurrences reach $0.48321380 > \frac{\sqrt{2}}{3}$, and exact near-critical variational minima $C_\ast(2) = \sqrt{22 + 10\sqrt{5}} < 6.67 < 9$ and $C_\ast(4) = 3\sqrt{3}$ (`variational_k2_min`, `variational_k4_min`).
- **Carlson–Griffiths pluricanonical capacity, flag-truncated Wronskians, & Diophantine bounds:** Uniform $[0, 1)$ bound on the log-singular Poincaré radial integral eliminating the $-\frac{1}{2}\log\log c$ puncture divergence (`carlson_griffiths_uniform_bound`, `unweighted_puncture_diverges`), the supermodular flag-truncated Cartan–Wronskian rearrangement inequality (`flag_truncated_rearrangement_le`) with exact Cauchy–Mirimanoff attainment and $\mathbb{Q}$-rational points on $Y^3 = 27 X Z (X + Y + Z)$ (`cauchy_mirimanoff_flag_exact_and_slack`, `exceptional_cubic_parametrization`), Buium $p$-derivations (`buiumDeriv_isJet`), global $\mathbb{Z}$ localized de Weger optima $\frac{11\cdot 3^9}{23}$ and $\frac{334748833}{138}$ (`deWeger_cap10_5_minimax_lower`, `deWeger_two_prime_chord_lower`), and self-contained Mason–Stothers $abc$ and Polynomial FLT (`mason_stothers`, `polynomial_flt`).
- **Non-collapsing mixed-characteristic flow legs & all $a \ge 1$ ideal-LCM ERH criteria:** Perfection of $`(\mathbb{Z}/p\mathbb{Z})[Q^{\mathbb{Q}_{\ge 0}}]`$ paired with $\mathbb{Z}$-torsion-free non-collapse $I_p^m \ne I_p^{m+1}$ (`frobenius_bijective_mod_p`, `legIdeal_pow_ne_succ`, `two_leg_scalar_intersection_iff`), power-weighted LCM summation by parts and RH base cases $1 \le k \le 8$ (`weighted_log_lcm`, `lcm_rh_base_cases`, `lcm_rh_cubic_cases_five_to_eight`), critical-line coherent phase alignment (`critical_line_pair_neg_at_zero`), and the 3-sample divided-slope prime-power decoder (`three_layer_stable_recovery`).
- **Weighted LCM sum via simultaneous jet minima:** The even-level Newton lattice of degree below $t^2$ has covolume exactly $\exp S(t)$, where $`S(t) = \sum_{j<t}(2j+1)\log\mathrm{lcm}(1,\ldots,j)`$. A $\zeta$-free bound $S(t) \ge (\frac{2}{3}t^3 - \frac{3}{2}t^2 - \frac{1}{6}t + 1)\log 2$ holds for every $t \ge 1$, and the exponent-one target $S(t) > \frac{2}{3}t^3 - t^{5/2}$ is checked in the kernel for $1 \le t \le 25$ (`joint_newton_covolume_eq_weighted_lcm`, `zeta_free_weighted_lcm_cubic_lower_exact`, `lcm_rh_target_one_to_twentyFive`).
- **Global Wronskians and reductions of open statements:** Every primitive triple $a + b = c$ admits a jet on all of $\mathbb{Z}$ whose Wronskian is `divRadical (a*b*c)`. This makes the abc inequality, with its exponent and constant unchanged, equivalent to a three-site fitting bound (`integer_global_attainment`, `fits_iff`, `naturalInequalityAt_iff`). Further submodules reduce the Skolem, field-counting, Artin, torsion and Fueter–Pólya statements to explicitly named estimates ([overview](#submodules-and-reductions-of-open-statements)).

**Number field counts.** The [Kummer reduction](ArithmeticJets/KummerCounting.lean) proves that ten explicit bounds, including class-group torsion and the Malle upper bound, are equivalent to one prescribed-ramification estimate with the original five-exponential constant. [That estimate remains open](docs/ACHIEVEMENTS.md#reduction-of-ten-number-field-bounds-to-one).

---

## Major Achievements Proven in This Repository

Full theorem statements, historical context, proof ideas, Lean declaration mappings, and executable verification links are documented in **[`docs/ACHIEVEMENTS.md`](docs/ACHIEVEMENTS.md)**, formalized in **[`Achievements.lean`](Achievements.lean)** + **[`ArithmeticJets.lean`](ArithmeticJets.lean)**, and exercised in CI by **[`scripts/verify_achievements.py`](scripts/verify_achievements.py)**:

| # | Major Proven Achievement | Lean 4 Formalization (`Achievements.lean` & `ArithmeticJets.lean`) | Manuscript & Docs |
|---|---|---|---|
| **1** | **Arakelov Bost–Harder–Narasimhan Jet Slopes:** $-\log T_j$ equals the $j$-th successive Arakelov slope of $`\overline{\mathcal{P}_{\le 2d}}`$, Harder–Narasimhan polygons have piecewise slopes $0, n, \ldots, kn$, and archimedean volumes cancel identically across congruence species | `arakelov_slope_eq_neg_log_transition`, `arakelov_degree_telescopes`, `harder_narasimhan_polygon_piecewise_slope`, `arakelov_two_species_volume_cancellation` | [`docs/ACHIEVEMENTS.md#1`](docs/ACHIEVEMENTS.md) · §6.1, Thm. 6.1(a) |
| **2** | **Open Question 2 Resolved ($\mathbb{Q}(\sqrt{101})$ & Gassmann Fields):** Asymptotic dichotomy outside $w_d \asymp s_r$, unimodular $10\times$ $\ell^\infty$-gap (`1` vs. `10`) giving count oscillation $> 1.48$ in $\mathbb{Q}(\sqrt{101})$, and $`\mathrm{GL}_3(\mathbb{F}_2)`$ mixed-degree prime asymmetry | `q101_unimodular_det`, `q101_unimodular_inv`, `q101_L1_iff_mod101`, `q101_basis0_min_sup_norm_one`, `q101_basis1_min_sup_norm_ten` | [`docs/ACHIEVEMENTS.md#2`](docs/ACHIEVEMENTS.md) · §5, Thm. 5.1(c) |
| **3** | **Open Question 1 Advances (Critical Scale, Dead-Zone, & $2\times 2$ Matrix):** $-4\log N$ smoothed Chebyshev threshold, $X$-stripped Hasse–Schmidt trinomial dead-zone barrier for $\deg P > N/2$, and $2\times 2$ split-block recurrence threshold $0.48321380 > \frac{\sqrt{2}}{3}$ | `hasse_schmidt_trinomial_dead_zone`, `hasse_schmidt_dead_zone_nontrivial`, `int_poly_natDegree_eq_zero_of_mod_p_period` | [`docs/ACHIEVEMENTS.md#3`](docs/ACHIEVEMENTS.md) · §4, Thm. 4.2 |
| **4** | **Depth-1 vs. Depth-2 Interpolation Phase Transition:** Non-polynomial global $\mathbb{Z}$-jet $12\binom{x}{4}$ and `CuspRing` $\mathbb{Q}[X^2, X^3]$ failure vs. $24 \mid c$ collapse on depth-2 $\mathbb{Z}[X]$ and global $(S_2)$ domains | `jetBinom4_isJet`, `jetBinom4_not_int_poly`, `depth2_zx_kills_nonpoly_binom4`, `cusp_compatible_not_interpolable` | [`docs/ACHIEVEMENTS.md#4`](docs/ACHIEVEMENTS.md) · §2, Thm. 2.2 |
| **5** | **Variational Near-Critical Constants & Subsequence Gap Law:** Exact variational sharpening $C_\ast(2) = \sqrt{22 + 10\sqrt{5}} \approx 6.6604 < 9$, $C_\ast(4) = 3\sqrt{3}$, and sharp $(X_r\log X_r)^{m+1}$ gap transition | `nearCritObj`, `variational_k2_min`, `variational_k4_min` | [`docs/ACHIEVEMENTS.md#5`](docs/ACHIEVEMENTS.md) · §4, Thms. 4.1(b), 4.3 |
| **6** | **All $a \ge 1$ Ideal-LCM ERH Criteria & $0.71\%$ Phase Alignment:** Elimination of $a \ge 16$ down to all $a \ge 1$, $+0.042385$ oscillation at $t = 7$, identical negative sign of all critical-line zero pairs at $x = 0$, & 3-sample decoder | `critical_line_pair_neg_at_zero`, `lcm_rh_base_cases`, `lcm_rh_cubic_cases_five_to_eight`, `lcm_rh_cubic_cases_one_to_eight`, `weighted_log_lcm_seven`, `three_layer_stable_recovery` | [`docs/ACHIEVEMENTS.md#6`](docs/ACHIEVEMENTS.md) · §6, Thms. 6.1(b), 6.3 |
| **7** | **Carlson–Griffiths Pluricanonical Capacity Uniformity:** Log-singular weight $(1 - \log\lVert s_i\rVert)^{-2}$ bounds radial puncture integrals uniformly in $[0, 1)$, eliminating the unweighted $\log(1 + \log c) \to \infty$ divergence | `cgRadialPrimitive`, `cgRadialPrimitive_hasDerivAt`, `unweightedRadialPrimitive_hasDerivAt`, `carlson_griffiths_uniform_bound`, `unweighted_puncture_diverges` | [`docs/ACHIEVEMENTS.md#7`](docs/ACHIEVEMENTS.md) · §7, Thm. 7.2 |
| **8** | **Flag-Truncated Wronskian, Cauchy–Mirimanoff Curves, & Exceptional Cubic:** Supermodular $\min$ bound, exact $dN$ attainment on $\gamma_{d,N}$ (Cartan slack $\ge 2N$ for odd $d \ge 5, d \ne 7$), & infinite $\mathbb{Q}$-points on $Y^3 = 27XZ(X+Y+Z)$ | `flag_truncated_rearrangement_le`, `cauchy_mirimanoff_flag_exact_and_slack`, `exceptional_cubic_parametrization`, `exceptional_cubic_outside_boundary` | [`docs/ACHIEVEMENTS.md#8`](docs/ACHIEVEMENTS.md) · §8, Thm. 8.1 |
| **9** | **Skolem positivity.** Lean reduces the ten archived conjuncts to the effective sign threshold and tame positivity. Integer Hankel determinants recover the sampled order. At rank at most two, four samples bound the sign threshold. [An executable Lean test](ArithmeticJets/RankTwoTest.lean) decides zero existence for any second-order integer recurrence. | `statement_iff`, `classFormHankel`, `sign_of_dets` | [Proof](ArithmeticJets/SkolemPositivity.lean) · [Scope and examples](docs/ACHIEVEMENTS.md#9-skolem-positivity) |

---

## Submodules and Reductions of Open Statements

These modules were added through reviewed pull requests by several agents. Each row links to the full statement in [`docs/ACHIEVEMENTS.md`](docs/ACHIEVEMENTS.md), whose Part II table indexes every submodule section, or to a research note. Where a statement is reduced rather than proved, the remaining estimate is named there.

| Module | Result | Key Lean Declarations | Docs |
|---|---|---|---|
| [`SimultaneousMinima`](ArithmeticJets/SimultaneousMinima.lean) | Block covolume $\exp S(t)$; for $Y \ge t^2 - 1$ the unnormalized product of zero-prefix minima is at least $\exp S(t)$, strictly if $t \ge 2$ and $Y > t^2 - 1$, and on $Y = t^8$ the binomially normalized product equals $\exp S(t)$; $k\binom{m}{k} \mid \mathrm{lcm}(1,\ldots,m)$; uniform $\zeta$-free cubic bound; exponent-one target for $t \le 25$ | `joint_newton_covolume_prod`, `mul_choose_dvd_lcmUpTo`, `zeta_free_weighted_lcm_cubic_lower_exact`, `lcm_rh_target_one_to_twentyFive` | [note](docs/SimultaneousMinima.pdf) · [entry](docs/ACHIEVEMENTS.md#simultaneous-jet-minima-and-the-weighted-lcm-sum) |
| [`LcmCrossings`](ArithmeticJets/LcmCrossings.lean) | A failure of the target at $t$ yields a prime-power crossing below $64t^2$ with at least as large a deficit | `interval_min`, `failure_witness`, `all_iff_crossings` | [note](docs/LcmCrossings.pdf) |
| [`GlobalWronskian`](ArithmeticJets/GlobalWronskian.lean), [`RationalAbc`](ArithmeticJets/RationalAbc.lean) | Global jet with Wronskian `divRadical (a*b*c)`; for coprime $a, b > 0$ the least three-site affine error of a non-collinear global jet is $\mathrm{divRadical}(abc)/(2c)$; abc equivalent to a uniform fitting bound | `integer_global_attainment`, `fits_iff`, `naturalInequalityAt_iff` | [entry](docs/ACHIEVEMENTS.md#global-wronskian-attainment-and-a-three-site-abc-criterion) |
| [`Flags`](ArithmeticJets/Flags.lean) | Local path inequalities, flag weights and cubic truncation counts for three-mark arrangements | `path_ordered`, `cubic_counts`, `cubic_counts_three`, `excess_zero_iff` | [note](docs/ThreeMarks.pdf) |
| [`FieldCounts`](ArithmeticJets/FieldCounts.lean), [`LocalIndex`](ArithmeticJets/LocalIndex.lean), [`FieldCountReduction`](ArithmeticJets/FieldCountReduction.lean), [`KummerRamification`](ArithmeticJets/KummerRamification.lean), [`RamificationFinite`](ArithmeticJets/RamificationFinite.lean) | At every $p \mid D$ some automorphism has permutation index between $1$ and $v_p(D)$; the ten field-counting bounds reduce to one prescribed-ramification estimate; $v_p(D) \le 2d^2$ gives finiteness in each degree | `exists_index_le_discr`, `statement_iff_unramified`, `valuation_discr_le`, `finite_of_ramification_support` | [entry](docs/ACHIEVEMENTS.md#reduction-of-ten-number-field-bounds-to-one) · [finiteness](docs/ACHIEVEMENTS.md#finiteness-for-prescribed-ramification-in-every-degree) |
| [`ExplicitHermite`](ArithmeticJets/ExplicitHermite.lean), [`QuadraticCounting`](ArithmeticJets/QuadraticCounting.lean), [`DiscriminantTransfer`](ArithmeticJets/DiscriminantTransfer.lean) | Explicit Hermite bound $d(2C+1)^{d+1}$ for fields of degree $d$ and bounded discriminant; at most $2\cdot 2^{\omega(m)}$ quadratic fields ramified only at primes dividing $m$; a fixed-discriminant count implies the prescribed-ramification estimate | `ncard_discr_le`, `quadratic_count`, `discr_rpow_le` | [Hermite](docs/ACHIEVEMENTS.md#an-explicit-hermite-count-in-each-degree) · [quadratic](docs/ACHIEVEMENTS.md#counting-quadratic-fields-by-ramification) · [transfer](docs/ACHIEVEMENTS.md#from-fixed-discriminants-to-prescribed-ramification) |
| [`KummerFibers`](ArithmeticJets/KummerFibers.lean) | At most $\ell^{[L:K]}$ torsion classes are realized in a fixed extension $L/K$ | `card_realizedClasses_le`, `torsion_le_of_cover` | [entry](docs/ACHIEVEMENTS.md#class-group-torsion-in-a-fixed-extension) |
| [`ArtinFactors`](ArithmeticJets/ArtinFactors.lean), [`ArtinProduct`](ArithmeticJets/ArtinProduct.lean), [`ArtinHolomorphic`](ArithmeticJets/ArtinHolomorphic.lean) | Local Euler factor on inertia invariants at every finite place, ramified ones included; the reciprocal Euler product is holomorphic and nonzero for $\Re(s) > 1$ | `exists_eulerFactor`, `hasProd_artin`, `differentiableOn_artinProduct` | [entry](docs/ACHIEVEMENTS.md#local-artin-euler-factors) · [product](docs/ACHIEVEMENTS.md#artin-products-over-finite-primes) |
| [`DedekindEuler`](ArithmeticJets/DedekindEuler.lean), [`DedekindQuotient`](ArithmeticJets/DedekindQuotient.lean) | Euler product and nonvanishing of $\zeta_K$ for $\Re(s) > 1$; the quotient statements are equivalent to entire continuation of the ratios | `dedekind_hasProd`, `dedekind_ne_zero`, `quotient_iff`, `compositum_iff` | [entry](docs/ACHIEVEMENTS.md#dedekind-zeta-and-its-quotients) |
| [`CMConjugation`](ArithmeticJets/CMConjugation.lean) | Uniform complex conjugate for roots of unity and for totally real or CM number subfields | `isCM_of_isOfFinOrder`, `cmFieldProperties` | [entry](docs/ACHIEVEMENTS.md#uniform-complex-conjugation) |
| [`ExplicitBounds`](ArithmeticJets/ExplicitBounds.lean), [`SkolemPeriod`](ArithmeticJets/SkolemPeriod.lean) | Skolem search bound and sharp Szpiro constant are primitive recursive; periodic zero sets give the first-zero bound | `computable_skolemExplicit`, `computable_szpiroFieldSharpConst`, `skolemBound_explicit_of_periodic` | [entry](docs/ACHIEVEMENTS.md#computability-of-explicit-bounds) |
| [`SkolemProblem`](ArithmeticJets/SkolemProblem.lean) and companions | The seven Skolem assertions are equivalent to two explicit estimates | `skolemStatement_iff`, `zeroTable_spec`, `skolem_algorithms_of_periodic` | [entry](docs/ACHIEVEMENTS.md#effective-skolem-algorithms) |
| [`SkolemPositivity`](ArithmeticJets/SkolemPositivity.lean) and companions | The Skolem positivity statement is equivalent to an effective sign threshold together with tame positivity; multiplicities are recovered by Hankel determinants after sampling | `statement_iff`, `classFormHankel`, `sign_of_dets` | [entry](docs/ACHIEVEMENTS.md#9-skolem-positivity) |
| [`OrderTwoPositivity`](ArithmeticJets/OrderTwoPositivity.lean), [`IntegerRootCutoff`](ArithmeticJets/IntegerRootCutoff.lean) | Primitive recursive decisions of global and eventual nonnegativity at order at most two; for distinct integer characteristic roots the sign depends only on parity from an index of order $\sqrt{H}$ | `positivityOrderTwo`, `integer_stable`, `integer_explicit` | [order two](docs/ACHIEVEMENTS.md#9-skolem-positivity) · [cutoff](docs/ACHIEVEMENTS.md#a-square-root-height-bound-for-integral-characteristic-roots) |
| [`FueterCollisions`](ArithmeticJets/FueterCollisions.lean), [`FueterExponents`](ArithmeticJets/FueterExponents.lean), [`FueterSearch`](ArithmeticJets/FueterSearch.lean), [`FueterThree`](ArithmeticJets/FueterThree.lean), [`FueterGaps`](ArithmeticJets/FueterGaps.lean), [`FueterCenters`](ArithmeticJets/FueterCenters.lean) | Rational collisions of $a^n + 3b^n$ for odd $n \ge 3$ need projective height $H > n/2$; injectivity for all odd $n \ge B$ reduces to odd primes and minimal composites below $B^2$; under the four-term height bound it reduces to a finite integer test; collisions in the 3-divisible residue classes need $3^{n-1-v_3(n)} \le 2H$; off the linear relation, collisions at a prime $q \ge 5$ need $H > q$; proportional collisions need $n < H\log 3$ | `collision_size`, `statement_iff_height_bound`, `minimal_exponents`, `tower_threshold` | [entry](docs/ACHIEVEMENTS.md#rational-collisions-of-odd-powers) · [exponents](docs/ACHIEVEMENTS.md#which-odd-exponents-need-an-injectivity-proof) |
| [`PluricanonicalCapacity`](ArithmeticJets/PluricanonicalCapacity.lean) | Roadmap pillar 3: the radial weights $(1 - \log t)^{-p}$ for $p = 0, 1, 2$ compared on SNC polydisks, with $0 \le \prod_j c(r_j) < 1$ and divergence for $p \le 1$; the adelic capacity comparison is conditional | `radial_weight_hierarchy`, `cg_polydisk_bound`, `singleLog_polydisk_tendsto_atTop` | [entry](docs/ACHIEVEMENTS.md) |
| [`MellinLandau`](ArithmeticJets/MellinLandau.lean) | Roadmap pillar 4: Mellin ramp transform $\frac{2}{s(s+2)}a^{-s}$, Landau positivity on the domain of integrability, sparse Hölder-strip sampling, Bohr means | `ramp_mellin_integral`, `mellin_offaxis_le`, `holder_strip_sampling`, `bohr_mean_cos` | [entry](docs/ACHIEVEMENTS.md) |

---

## Core Algebraic Modules (`ArithmeticJets.lean`)

| Section in `ArithmeticJets.lean` | Mathematical Statement | Key Lean Declarations | Manuscript Ref. |
|---|---|---|---|
| **1. `AbstractJet`** | Three-branch & product Wronskian divisibility without additivity; $\mathrm{Ext}^1$ three-site defect & quadratic Newton interpolation iff $abc \mid (cu - av)$ | `IsJet`, `wronskian_dvd_branches`, `wronskian_dvd_of_isCoprime`, `wronskian_dvd_of_isJet`, `poly_wronskian_dvd`, `defect_iff`, `interpolate_iff`, `three_site_poly_interp_iff` | §2, Thm. 2.2(a)–(b) |
| **2. `DepthOneCounterexample`** | Pairwise `IsRelPrime` triple $(X^2, X^3, X^2 + X^3)$ in $\mathbb{Q}[X^2, X^3]$ with compatible data $(X^6, 0)$ violating product divisibility and $R[T]$-interpolation | `CuspRing`, `cusp_pairwise_isRelPrime`, `cusp_relPrime_not_mul_dvd`, `cusp_compatible_not_interpolable` | §2, Thm. 2.2(c) |
| **3. `BuiumJet` & `BezoutMinimax`** | $\delta_p(x) = (x - x^p)/p \in \mathcal{J}^1(\mathbb{Z})$; sharp 3-node affine minimax attainment $\frac{\lvert cu - av \rvert}{2c}$ and de Weger 3-node bound $\frac{19683}{46}$ | `buiumDeriv_jet_self`, `buiumDeriv_jet_ne`, `buiumDeriv_isJet`, `integer_wronskian`, `exists_optimal_jet_on_triple`, `integer_triple_attainment`, `affine_minimax`, `de_weger_jet_cert` | §2, Prop. 2.3; §3, Thm. 3.1(b)–(c) |
| **4. `FunctionFieldAbc`** | $\frac{d}{dt}$ satisfies `IsJet`; full Mason–Stothers $\max(\deg a, \deg b, \deg c) + 1 \le \deg\mathrm{rad}(abc)$ and self-contained Polynomial FLT ($n \ge 3$) | `derivative_isJet`, `mason_stothers`, `polynomial_flt` | §9, Thm. 9.1 |
| **5. `MixedCharNonCollapse`** | Perfection of $`\mathbb{F}_p[Q^{\mathbb{Q}_{\ge 0}}]`$; free $\mathbb{Z}$-torsion-free quotient by $I_p = (Q^1 - p)$; $I_p^m \ne I_p^{m+1}$; primality; two-leg intersection $(p(p^{u-v} - 1))$ | `frobenius_surjective_mod_p`, `frobenius_bijective_mod_p`, `mem_legIdeal_iff_modLeg_eq_zero`, `legIdeal_quotient_torsionFree`, `legElem_pow_mul_mem_pow_succ_iff`, `legIdeal_pow_ne_succ`, `legIdeal_ne_sq`, `polyLegIdeal_isPrime`, `two_leg_scalar_intersection_iff` | §1, Thm. 1.1 |
| **6. `LocalizedMinimax`** | Global $\mathbb{Z}$ cap $(10, 5)$ witness & Dirichlet circle lower bound $\frac{11\cdot 3^9}{23}$; infinite-cap $\{3, 23\}$ witness & 3-site chord lower bound $\frac{334748833}{138}$ | `deWegerLocJet`, `deWegerLocJet_affine_error`, `slope_forces_period`, `deWeger_cap10_5_minimax_lower`, `deWegerTwoPrimeJet`, `deWegerTwoPrimeJet_affine_error`, `deWeger_two_prime_chord_lower` | §3, Thm. 3.1(c) |
| **7. `CharacteristicPRecurrenceCollapse`** | $(X^{p^k} - 1) = (X - 1)^{p^k}$ over $`\mathbb{F}_p`$; any divisor $B$ with $B(1) \ne 0$ is a unit; mod $p$ period forces $`\deg_{\mathbb{Z}} B = 0`$ | `X_pow_char_pow_sub_one`, `isUnit_of_dvd_X_pow_char_pow_sub_one`, `dvd_X_sub_one_pow_of_dvd_mul_and_period`, `int_poly_natDegree_eq_zero_of_mod_p_period` | §4, Thms. 4.1–4.2 |
| **8. `FlagTruncatedSupermodularity`** | For decreasing contacts and distinct orders $k_i \le n$, $`\sum_{i=0}^{r-1}\min(k_i,e_i)\le\sum_{i=0}^{r-1}\min(n-i,e_i)`$ | `min_supermodular`, `flag_truncated_rearrangement_le`, `flag_truncated_le_cartan_untruncated` | §8, Thm. 8.1(a) |
| **9. `DedekindLcmAndSlopeRecovery`** | Power-weighted summation by parts for $\log\mathrm{lcm}(1,\ldots,j)$; RH base cases $1 \le t \le 4$ & exact $t = 7$ evaluation; 3-sample divided-slope decoder & $\ell^1$ noise norm $\frac{8q}{4q^2 - 1}$ | `power_weighted_sum`, `square_weighted_sum`, `weighted_log_lcm`, `lcm_rh_base_cases`, `weighted_log_lcm_seven`, `squareJump_ramp`, `squareJump_affine`, `squareJump_l1_norm`, `three_error`, `three_layer_stable_recovery` | §6, Thms. 6.1(b), 6.3 |

---

## Three-point configurations

[The note on flag counts](docs/ThreeMarks.pdf) ([source](docs/ThreeMarks.tex)) gives a disjoint-path proof of general position in every odd dimension and computes the resulting radical. Its arithmetic height inequality remains open. [The Lean submodule](ArithmeticJets/Flags.lean) checks local path inequalities, flag weights and cubic truncations. The global geometric proofs are in the note.

Run `node scripts/triangles.js` to check all 646,422 maximal minors in odd dimensions 3 through 11 using exact integers. [Expected output](scripts/triangles.txt) is included. This replay is independent of the Lean audit.

## Constants & Thresholds

| Domain | Quantity / Regime | Exact Expression or Certified Value | Verification |
|---|---|---|---|
| **De Weger Minimax** ($2 + 3^{10}\cdot 109 = 23^5$, $W = 3^9\cdot 23^4$) | Level 1: 3-node $\{0, 2, 23^5\}$ on $\mathcal{J}^1(\mathbb{Z})$ | $\frac{19683}{46} \approx 427.8913$ | Lean: `de_weger_jet_cert` |
| **De Weger Minimax** | Level 2: $\{3, 23\}$-localized, caps $(10, 5)$ on $\mathbb{Z}$ | $\frac{11 \cdot 3^9}{23} = \frac{216513}{23} \approx 9413.6087$ | Lean: `deWegerLocJet_affine_error`, `deWeger_cap10_5_minimax_lower` |
| **De Weger Minimax** | Level 3: $\{3, 23\}$-localized, infinite caps on $\mathbb{Z}$ | $\frac{334748833}{138} \approx 2425716.1812$ | Lean: `deWegerTwoPrimeJet_affine_error`, `deWeger_two_prime_chord_lower` |
| **De Weger Minimax** | Level 4: Unlocalized global $\mathcal{J}^1(\mathbb{Z})$ (forced $\deg = 109$) | $\mathcal{E} \in (5.63770, 5.63774) \times 10^{505}$ (witness $5.63773357 \times 10^{505}$) | `scripts/verify_certificates.py` (§3, Thm. 3.1(c)) |
| **Polynomial Rigidity** | Infinite Mahler threshold over $`\mathcal{O}_K`$ (order $m = k - 1$) | $`\limsup_{n\to\infty} \frac{\log(1 + \lVert f(n) \rVert_{\mathcal{O}_K})}{n^{1/k}} < \frac{1}{[K : \mathbb{Q}]}`$ (sharp) | `ArithmeticJetTheory.pdf` (§4, Thm. 4.1(a)) |
| **Polynomial Rigidity** | Near-critical variational constant $C_\ast(k) = \min_{x>1}\Big(2x + \frac{8x}{k(x^2-1)}\Big)$ | $C_\ast(2) = \sqrt{22 + 10\sqrt{5}} \approx 6.66038135$, $C_\ast(4) = 3\sqrt{3} \approx 5.19615242$ | Lean: `variational_k2_min`, `variational_k4_min`; `scripts/verify_achievements.py` |
| **Polynomial Rigidity** | Finite $2\times 2$ split-block matrix recurrence ($a = 2$, $\alpha = \frac{1}{2}$) | $\lambda_{\mathrm{mat}}(2) = \sup_{2/3 < s < 1} \frac{V_2(s)}{\sqrt{1+s}} \approx 0.48321380 > \lambda_- = \frac{\sqrt{2}}{3} \approx 0.47140452$ | `scripts/verify_achievements.py` (§4, Thm. 4.2(c)) |
| **Polynomial Rigidity** | Optimal inward site-insertion log step-modulus on $\{0,\ldots,N\}$ | $\kappa_{m+1} = \left(\frac{2}{3}\right)^{1/(m+1)}$; subsequence gap threshold $(X_r \log X_r)^{m+1}$ | `scripts/verify_achievements.py` (§3, Thm. 3.1(a); §4, Thm. 4.3) |
| **Flag-Truncated Wronskian** | Cauchy–Mirimanoff curves $\gamma_{d, N}$ in $\mathbb{P}^2$ (odd $d \ge 3, N \ge 1$) | Exact equality $\mathcal{K}(\gamma_{d,N}) = dN = N_{\mathrm{flag}}^{(2)} - 6$; Cartan slack $\ge 2N$ ($d \ge 5, d \ne 7$) | Lean: `cauchy_mirimanoff_flag_exact_and_slack`; `scripts/verify_achievements.py` |
| **Dedekind & LCM Spectra** | $\mathbb{Q}(\sqrt{101})$ unimodular basis oscillation ratio ($w_d / m_r \in [1.8, 2.0]$) | $\frac{1 + 2e^{-1}}{1 + \sum_{k=1}^\infty (2k+3)^2 e^{-5k}} \approx 1.48266969 > 1.48$ ($10\times$ $\ell^\infty$ gap) | Lean: `q101_basis1_min_sup_norm_ten`; `scripts/verify_achievements.py` |
| **Dedekind & LCM Spectra** | Shifted RH LCM threshold & unconditional oscillations ($a \ge 1$) | $c_{\mathrm{RH}} = 2(2 + \gamma_{\mathrm{E}} - \log 4\pi) \approx 0.09238284$; $W(\log 7) \approx +0.04238522$; $W(0) \approx -0.09129499$ | Lean: `lcm_rh_base_cases`, `lcm_rh_cubic_cases_five_to_eight`, `critical_line_pair_neg_at_zero` |
| **Weighted LCM Sum** | Cubic coefficient of $\zeta$-free lower bounds for $S(t)$ | $\frac{2}{3}\log 2 \approx 0.462098$ (all $t \ge 1$); Chebyshev $0.614195$; one-sided 1260-periodic kernel $0.620606$; target $\frac{2}{3}$ | Lean: `zeta_free_weighted_lcm_cubic_lower_exact`; `scripts/verify_simultaneous_minima.py` |
| **Weighted LCM Sum** | Exponent-one target $S(t) > \frac{2}{3}t^3 - t^{5/2}$ | Kernel: $1 \le t \le 25$; floating point: $t \le 10^5$; exact integer replay: $t \le 10^7$ | Lean: `lcm_rh_target_one_to_twentyFive`; `scripts/lcm_crossings.js` |
| **Global Wronskian** | Least three-site affine error of a non-collinear global jet, coprime $a, b > 0$, $a + b = c$ | $\frac{\mathrm{divRadical}(abc)}{2c}$, attained by a global jet | Lean: `fits_iff` |
| **Odd-Power Collisions** | Height of a rational collision of $a^n + 3b^n$ | $n \le H\log 7 < 2H$ | Lean: `exponent_le_log`, `collision_size` |
| **Padé–Chudnovsky ($\sqrt[3]{2}$)** | Content density $b_\ast$ & asymptotic irrationality exponent $\kappa(b_\ast)$ | $b_\ast = \frac{3}{2}\log 3 - \frac{\pi}{2\sqrt{3}} \approx 0.74101875$; $\kappa(0) \approx 2.94709 < 2.948$; $\kappa(b_\ast) \approx 2.42971 < 2.430$ | `scripts/verify_certificates.py` (§9, Thm. 9.2) |

---

## Skolem search and positivity

Lean reduces the seven Skolem assertions to the explicit zero-periodicity and sign estimates. The proof constructs a finite zero-set description and implements the search in both coefficient conventions. [Proof and remaining estimates](docs/ACHIEVEMENTS.md#effective-skolem-algorithms) · [Lean](ArithmeticJets/SkolemProblem.lean)

For simple recurrences with distinct integer roots, Lean gives a [finite sign and zero test](docs/ACHIEVEMENTS.md#a-square-root-height-bound-for-integral-characteristic-roots) through index $O(k\sqrt H\log(1+kH))$ for positive order $k$ and height bound $H$.

## Dedekind zeta

Lean proves the number-field Euler product and nonvanishing for $\Re(s)>1$. Both [Dedekind quotients](docs/ACHIEVEMENTS.md#dedekind-zeta-and-its-quotients) are holomorphic there. Their entire continuation remains open. Any entire extension of $(s-1)\zeta_K(s)$ is [nonzero on $\Re(s)=1$](docs/ACHIEVEMENTS.md#no-zeros-on-the-right-boundary-of-the-critical-strip), so the ERH zero test reduces to the open critical strip.

## Sampling arithmetic jets

[The sampling supplement](docs/SampledGrowth.pdf) ([TeX](docs/SampledGrowth.tex)) gives the sharp strict-inequality gap criterion at the scale of §4 throughout the available finite rigidity range. It also treats a smaller growth scale, including the number of nonpolynomial solutions at the pointwise endpoint. The final part of §2 recovers the weighted LCM product from finite jet minima. The proofs are written arguments and the collective lower bound remains open.

## Simultaneous jet minima

[The simultaneous minima note](docs/SimultaneousMinima.pdf) ([TeX](docs/SimultaneousMinima.tex)) addresses Issue #2. For every grid $Y \ge t^2 - 1$ the unnormalized product of zero-prefix minima is at least the lattice covolume $\exp S(t)$, strictly if $t \ge 2$ and $Y > t^2 - 1$. On the long grid $Y = t^8$ the binomially normalized product equals the covolume. On the minimal grid the target becomes a successive-minima inequality. So any improvement must come from arithmetic, not geometry. [Lean](ArithmeticJets/SimultaneousMinima.lean) proves the covolume identity, the short-grid witness, the $\zeta$-free cubic bound for every $t$, and the target for $t \le 25$. Run `python3 scripts/verify_simultaneous_minima.py` for the range $t \le 10^5$ and every constant quoted in the note.

## Order-two positivity decisions

[Two primitive recursive tests](ArithmeticJets/OrderTwoPositivity.lean) decide global and eventual nonnegativity for the archived valid lists of length at most two. The [proof and examples](docs/ACHIEVEMENTS.md#integer-decisions-for-global-and-eventual-nonnegativity) use a fixed number of integer comparisons on the even and odd subsequences. Orders three through five remain open here.

## Weighted LCM crossings

[The crossing argument](docs/LcmCrossings.pdf) ([TeX](docs/LcmCrossings.tex)) reduces §6(a) at exponent one to prime powers whose LCM jump straddles the slope of the target. Any failure at $t$ yields a crossing below $64t^2$ with at least as large a deficit. [Lean](ArithmeticJets/LcmCrossings.lean) proves the finite reduction and makes the cofinal positivity hypothesis explicit. The note proves that hypothesis by elementary estimates. Positivity at all crossings remains open.

Run `node scripts/lcm_crossings.js` to check the bound through ten million. The script scans 665,134 prime powers and needs four full slack comparisons for the coefficient-one bound. The [expected output](scripts/lcm_crossings.txt) includes a separate stronger test starting at 65,536.

## Artin Euler products

Lean proves the Euler product is holomorphic and nonzero for every finite-dimensional complex representation in the half-plane $\Re(s)>1$. [Determinant bound and proof](docs/ACHIEVEMENTS.md#artin-products-over-finite-primes) · [Lean](ArithmeticJets/ArtinHolomorphic.lean)

## Theory Roadmap (Next Analytic Formalization Targets)

[`ArithmeticJetTheory.pdf`](ArithmeticJetTheory.pdf) establishes the full analytic, Arakelov-geometric, and Diophantine theory built atop [`ArithmeticJets.lean`](ArithmeticJets.lean) and [`Achievements.lean`](Achievements.lean). The next deep analytic components queued for Lean formalization are:

1. **Full Hankel Rank Bootstrap & Matrix Recurrence Projection (`0.4832` theorem, §4):** Coupling the formalized characteristic $p$ spectral kernel (`int_poly_natDegree_eq_zero_of_mod_p_period`) and Hasse–Schmidt dead-zone theory (`hasse_schmidt_trinomial_dead_zone`) with centered Jensen bounds and coordinate-projected $2\times 2$ split-block covolume estimates.
2. **Chebyshev–Minkowski Theta Factorization & Field-Isomorphism Invariant (§6.1):** Coupling the formalized Arakelov Bost–Harder–Narasimhan slopes (`arakelov_slope_eq_neg_log_transition`, `harder_narasimhan_polygon_piecewise_slope`) with Gaussian lattice sums $\Theta_{\Lambda_j}$ separating Gassmann-equivalent fields.
3. **High-Dimensional Polydisk Poisson Averaging for Pluricanonical Capacity (§7):** Extending the formalized $1$-dimensional Carlson–Griffiths uniform radial bound (`carlson_griffiths_uniform_bound`) across SNC polydisk covers of projective $n$-folds via plurisubharmonicity and the adelic Product Formula.
4. **Mellin–Landau Positivity & Bohr Almost-Periodicity for Dedekind Zeta Spectra (§§5–6):** Coupling the formalized LCM summation by parts, finite base cases $1 \le k \le 8$, and critical-line phase alignment (`weighted_log_lcm`, `lcm_rh_cubic_cases_five_to_eight`, `critical_line_pair_neg_at_zero`) with Landau's theorem for non-negative Dirichlet integrals to formalize the full analytic converse of $\mathrm{ERH}(\zeta_K)$.

---

## What the Computer Checks and What Is Trusted

Every push (across `main`, `master`, and all feature branches) and every pull request runs a single, deterministic verification job in [`.github/workflows/lean.yml`](.github/workflows/lean.yml):

- **The Lean 4 kernel (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`)** type-checks every definition, lemma, and theorem across both libraries and their submodules with `lake build --wfail` (warnings treated as errors).
- **Zero compiler-trust or proof-bypass tokens.** [`scripts/check_forbidden.py`](scripts/check_forbidden.py) strips Lean line and nested block comments and rejects `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `@[extern`, `native_decide`, `decide`, `debug.skipKernelTC`, and `Task.spawn` across `ArithmeticJets.lean`, `Achievements.lean`, and any submodules, and enforces Mathlib's 100-character line limit. Because both `decide` and `native_decide` are banned, no theorem relies on `Lean.ofReduceBool` or `Lean.trustCompiler`.
- **Dynamic 100%-coverage kernel axiom audit.** [`scripts/check_axioms.py`](scripts/check_axioms.py) dynamically parses all Lean library sources (`ArithmeticJets.lean`, `Achievements.lean`, and submodules) to discover every `theorem` and `lemma`, fails if any declaration is omitted from [`scripts/AuditAxioms.lean`](scripts/AuditAxioms.lean), and checks the output of `lake env lean scripts/AuditAxioms.lean` to guarantee that every proved proposition depends **only** on subsets of `{propext, Classical.choice, Quot.sound}`.
- **Executable verification of all documented achievements, TeX/Markdown sync, & certificates.** [`scripts/verify_achievements.py`](scripts/verify_achievements.py) executes standalone mathematical tests across all documented achievements and verifies that every Lean declaration cited in [`docs/ACHIEVEMENTS.md`](docs/ACHIEVEMENTS.md) exists in the Lean sources. [`scripts/check_readme.py`](scripts/check_readme.py) validates GitHub Flavored Markdown and MathJax compatibility across both `README.md` and `docs/ACHIEVEMENTS.md`. [`scripts/check_tex_sync.py`](scripts/check_tex_sync.py) and [`scripts/verify_certificates.py`](scripts/verify_certificates.py) verify manuscript declaration sync and all 8 numerical certificates, and `pdflatex` compiles `ArithmeticJetTheory.tex` cleanly with `-halt-on-error`.

---

## Reproducing Locally

Install [`elan`](https://github.com/leanprover/elan), then from the repository root:

```bash
# 1. Fetch precompiled Mathlib v4.36.0 oleans and build all targets with warnings-as-errors
lake exe cache get
lake build --wfail

# 2. Enforce source hygiene and GitHub Markdown/MathJax compatibility (README + docs/ACHIEVEMENTS.md)
python3 scripts/check_forbidden.py
python3 scripts/check_readme.py

# 3. Audit kernel axioms across 100% of proved propositions in ArithmeticJets.lean & Achievements.lean
lake env lean scripts/AuditAxioms.lean | tee axioms.txt
python3 scripts/check_axioms.py axioms.txt

# 4. Execute all achievement verifications, TeX-to-Lean sync, and numerical certificates
python3 scripts/verify_achievements.py
python3 scripts/check_tex_sync.py
python3 scripts/verify_certificates.py

# 5. Recompile the LaTeX manuscript cleanly from source
mkdir -p /tmp/texbuild
pdflatex -interaction=nonstopmode -halt-on-error -output-directory /tmp/texbuild ArithmeticJetTheory.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory /tmp/texbuild ArithmeticJetTheory.tex
```
