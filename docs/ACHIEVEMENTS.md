# Major Mathematical Achievements Proven in `arithmetic-jets`

This document records the main mathematical results in the manuscript and topic modules ([`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) · [`ArithmeticJetTheory.tex`](../ArithmeticJetTheory.tex)), formally verified in Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) in [`Achievements.lean`](../Achievements.lean) and [`ArithmeticJets.lean`](../ArithmeticJets.lean) without `sorry`, custom axioms, `decide`, or `native_decide`, and executed in CI by [`scripts/verify_achievements.py`](../scripts/verify_achievements.py).

## Overview Table

| # | Achievement | Manuscript Ref. | Lean 4 Kernel Declarations | CI Verification Function |
|---|---|---|---|---|
| **1** | Arakelov / Bost–Harder–Narasimhan characterization of jet transition heights $`-\log T_j`$ & two-species volume cancellation | §6.1, Thm. 6.1(a) | `arakelovDegree`, `transitionHeight`, `arakelov_slope_eq_neg_log_transition`, `arakelov_degree_telescopes`, `harder_narasimhan_polygon_piecewise_slope`, `arakelov_two_species_volume_cancellation` | `verify_achievement_1_arakelov` |
| **2** | Resolution of Open Question 2: asymptotic dichotomy, $\mathbb{Q}(\sqrt{101})$ unimodular basis $10\times$ separation & $> 1.48$ oscillation, and $`\mathrm{GL}_3(\mathbb{F}_2)`$ Gassmann prime asymmetry | §5, Thm. 5.1(c) | `q101_unimodular_det`, `q101_unimodular_inv`, `q101_L1_iff_mod101`, `q101_basis0_min_sup_norm_one`, `q101_basis1_min_sup_norm_ten` | `verify_achievement_2_q101_and_gassmann` |
| **3** | Advances on Open Question 1: critical-scale $-4\log N$ Chebyshev functional, Hasse–Schmidt trinomial dead-zone barrier ($\deg P > N/2$), & $2\times 2$ matrix recurrence $0.48321380 > \frac{\sqrt{2}}{3}$ | §4, Thm. 4.2 | `trinomOp0`, `trinomOpPos`, `hasse_schmidt_trinomial_dead_zone`, `hasse_schmidt_dead_zone_nontrivial`, `X_pow_char_pow_sub_one`, `int_poly_natDegree_eq_zero_of_mod_p_period` | `verify_achievement_3_finite_rigidity_and_dead_zone` |
| **4** | Depth-1 vs. Depth-2 polynomial interpolation phase transition: non-polynomial $\mathbb{Z}$-jet $12\binom{x}{4}$ & `CuspRing` $\mathbb{Q}[X^2, X^3]$ vs. global depth-2 $\mathbb{Z}[X]$ collapse | §2, Thm. 2.2(b)–(c) | `jetBinom4`, `twentyFour_dvd_four_consecutive`, `jetBinom4_isJet`, `fourthDiff_poly_dvd_twentyFour`, `jetBinom4_not_int_poly`, `depth2_zx_kills_nonpoly_binom4`, `cusp_compatible_not_interpolable` | `verify_achievement_4_depth1_vs_depth2` |
| **5** | Variational near-critical rigidity constants $`C_\ast(2) = \sqrt{22 + 10\sqrt{5}} < 9`$, $`C_\ast(4) = 3\sqrt{3}`$ & sharp $`(X_r\log X_r)^{m+1}`$ subsequence gap threshold | §4, Thms. 4.1(b), 4.3 | `nearCritObj`, `variational_k4_min`, `variational_k2_min` | `verify_achievement_5_variational_and_subseq_gap` |
| **6** | All $a \ge 1$ ideal-LCM equivalences of RH & $`\mathrm{ERH}(\zeta_K)`$, $+0.042385$ oscillation at $t = 7$, $0.71\%$ critical-line phase alignment at $x = 0$, & 3-sample divided-slope decoder | §6, Thms. 6.1(b), 6.3 | `critical_line_pair_neg_at_zero`, `lcm_rh_cubic_cases_five_to_eight`, `lcm_rh_cubic_cases_one_to_eight`, `lcm_rh_base_cases`, `weighted_log_lcm`, `weighted_log_lcm_seven`, `squareJump_affine`, `three_layer_stable_recovery` | `verify_achievement_6_lcm_erh_and_decoder` |
| **7** | Carlson–Griffiths / Poincaré pluricanonical capacity: eliminating the $-\frac{1}{2}\log\log c$ puncture loss with uniform $O(1)$ archimedean evaluation | §7, Thm. 7.2 | `cgRadialPrimitive`, `unweightedRadialPrimitive`, `cgRadialPrimitive_hasDerivAt`, `unweightedRadialPrimitive_hasDerivAt`, `carlson_griffiths_uniform_bound`, `unweighted_puncture_diverges` | `verify_achievement_7_carlson_griffiths` |
| **8** | Smith-form & flag-truncated Cartan–Wronskian hierarchy, two-parameter Cauchy–Mirimanoff exact equality ($`\gamma_{d,N}`$), & unconditional $\mathbb{Q}$-rational points on $Y^3 = 27XZ(X+Y+Z)$ | §8, Thm. 8.1 | `exceptional_cubic_parametrization`, `exceptional_cubic_outside_boundary`, `cauchy_mirimanoff_poly_roots`, `cauchy_mirimanoff_flag_exact_and_slack`, `min_supermodular`, `flag_truncated_rearrangement_le`, `flag_truncated_le_cartan_untruncated` | `verify_achievement_8_cauchy_mirimanoff_and_cubic` |
| **9** | Skolem positivity and exact multiplicity after sampling | [Lean module](../ArithmeticJets/SkolemPositivity.lean) | `statement_iff`, `classFormHankel`, `sign_of_dets` | `verify_skolem` |
| **10** | Smith factors of finite jet quotients and a sharp minimum on consecutive sites | [Interpolation](Interpolation.pdf) | `Interpolation.smith`, `Interpolation.grid_embedding`, `Interpolation.alpoge_iff_diameter` | `verify_interpolation` |

---

## Interpolation on arbitrary finite sets of integers

Fix a finite set $A$ of integers and $m\ge 0$. Let $J_m(A)$ consist of assignments for which congruence of two sites modulo $p^{m+k}$ implies congruence of the two values modulo $p^k$, for every prime $p$ and $k\ge 0$. Every such assignment extends to all integers by successive applications of the Chinese remainder theorem. At $m=1$ these are precisely the restrictions of global jets up to an additive constant.

**Classification.** The finite group $H_m(A)=J_m(A)/\mathbb Z[X]|_A$ measures failure of integral polynomial interpolation. For each prime dividing a gap, start with the empty set $B$ and repeatedly select an unused $x$ minimizing

$$
e_p(B,x)=\sum_{b\in B} v_p(x-b)-\max_{b\in B}\max(0,v_p(x-b)-m).
$$

The empty maximum is zero. Record the cost and insert $x$ into $B$. Each run gives sorted exponents for the cyclic factors of the $p$-primary component. Different primes may use different orders. The proof divides the Newton product by $p^{e_p(B,x)}$, checks congruences even between two unused sites, and splits off a cyclic summand at each step. For example, at order one the sets $\{0,1,2,8,18\}$ and $\{0,1,2,9,17\}$ give nontrivial invariant factors $(2,12,14280)$ and $(2,6,28560)$. Both groups have order $342720$.

**Sharp minimum and largest factor.** The obstruction group on $n$ consecutive integers embeds into $H_m(A)$ whenever $n\le\lvert A\rvert$. Its exponents at $p$ are $v_p(j!)-\max(0,\lfloor\log_p j\rfloor-m)$ for $1\le j<n$, with zero at $j=0$. Monicity and degree separate the normalized grid columns after restriction to arbitrary sites. The least positive multiplier $M_m(A)$ making every assignment interpolable is the group exponent. Its valuation is exactly $\max_{x\in A} e_p(A\setminus\{x\},x)$.

**Three sites and rational abc.** For $a+b=c$ with $a,b>0$, write $g=\gcd(a,b)$ and $R=\mathrm{rad}(abc)$. On $\{0,a,c\}$ the first-order factors are $\mathrm{rad}(g)$ and $gR$. When $g=1$, the centered Wronskian divided by $abc/R$ modulo $R$ identifies the class of each assignment. For $n\ge 0$, let $K_n$ be three iterations of $x\mapsto 2^x$ starting at $12n+90$. Alpöge's archived rational abc statement is equivalent to

$$
\mathrm{diam}(A)\le K_n M_1(A)^{1+1/(n+1)}
\qquad(\lvert A\rvert\ge 3,\ n\ge 0).
$$

The forward implication uses the extreme sites and one interior site, then divisibility of multipliers under inclusion. Primitive triples give the converse. The uniform estimate remains open.

**Lean 4 Kernel Declarations:** `Interpolation.smith`, `Interpolation.primary_smith`, `Interpolation.global_jet_iff`, `Interpolation.extend_integers`, `Interpolation.multiplier_val`, `Interpolation.grid_smith`, `Interpolation.grid_embedding`, `Interpolation.triple_smith`, `Interpolation.wronskian_coordinate`, `Interpolation.alpoge_iff_diameter`

[Proof and examples](Interpolation.pdf) · [Lean modules](../ArithmeticJets/Interpolation/) · [Independent check](../scripts/verify_interpolation.py). The function `verify_interpolation` computes a jet basis by generalized CRT, expresses monomials in that basis and compares the gcds of minors with the predicted Smith factors.

## From fixed discriminants to prescribed ramification

[DiscriminantTransfer.lean](../ArithmeticJets/DiscriminantTransfer.lean) proves a sufficient condition for the prescribed-ramification estimate. Write $T_5$ for five iterations of $x \mapsto 2^x$. Suppose the number of subfields of degree $d$ with absolute discriminant $D>0$ is at most $`T_5(2^{(d+4)^4}(h+1)^6) D^{1/(h+1)}`$ for all natural $d,h$. Then the count with ramification supported on $m>0$ is at most $`T_5(2^{7(d+4)^4}(g+1)^6) m^{1/(g+1)}`$. The fixed-discriminant hypothesis has a smaller constant than the original multiplicity conjecture and remains open.

Set $B=2d^2$ and $h+1=2(B+1)(g+1)$. Each prime dividing $m$ allows at most $B+1$ discriminant exponents, and $D \le m^B$. Thus each fiber uses at most half the available exponent of $m$. Primes at least $N=(B+1)^{2(g+1)}$ pay for their exponent choices from the other half. Smaller primes contribute at most $(B+1)^N$. A strict increase in the tower input absorbs this factor along with the change in precision.

The proof uses `exists_discriminant_patterns`, `prime_support_bound`, `discr_rpow_le`, `tower_square_step`, `transfer_cost` and `unramified_of_multiplicity`. The [verification suite](../scripts/verify_achievements.py) checks empty and repeated prime support, the prime cutoff and the strict gap in tower inputs using integer arithmetic.

---

## Finiteness for prescribed ramification in every degree

Let $K$ have degree $d$ and absolute discriminant $D$. For every prime $p$, the [trace argument](../ArithmeticJets/RamificationFinite.lean) gives $v_p(D)\le 2d^2$. Thus if every prime dividing $D$ divides a fixed positive integer $m$, then $D\mid m^{2d^2}$. Hermite’s theorem gives finiteness of the set of such subfields of $\overline{\mathbb Q}$ in each degree.

To see the local bound, suppose $p^{2d}$ divides $\mathrm{Tr}(xy)$ for every integral $y$. Taking $y=x^{k-1}$ controls the power sums of the conjugates of $x$. Newton’s identities imply divisibility of $k$ times the $k$-th elementary symmetric function by $p^{2d}$. For $1\le k\le d$, a Bézout identity removes $k$ at a cost of at most $d$ powers of $p$. Vieta’s formula then shows that $(x/p)^d$ is integral, so $x/p$ is integral.

Write $A$ for the integral trace matrix and $r=v_p(D)$. Applying the resulting divisibility test repeatedly to each column of the adjugate shows that $p^{\max(r-2d,0)}$ divides every entry. Taking determinants in $\mathrm{adj}(A)A=\det(A)I$ gives $d\max(r-2d,0)+r\le dr$, hence the bound.

The quantitative inequality remains open in general. It suffices to prove it for squarefree $m$, since replacing $m$ by its radical preserves the set of fields and can only decrease the right side.

- **Lean declarations** include `cancel_small_factor`, `dvd_pow_of_power_sums`, `trace_matrix_dvd_of_power_sums`, `det_factorization_le_of_mulVec`, `valuation_discr_le`, `discr_dvd_of_support`, `finite_of_ramification_support` and `unramified_iff_squarefree_card`.
- The [verification suite](../scripts/verify_achievements.py) checks Newton’s identity and the integer cancellation bound at small primes, including primes dividing the coefficient index.

---

## Uniform count for ramification at small primes

[SmallPrimeCost.lean](../ArithmeticJets/SmallPrimeCost.lean) bounds the number of fields of degree at most $d$ ramified only at primes at most $d$. For $N=(d!)^{2d^2}$ and $C=(N2^d+2)^d2^d$, the bound is

$$
W(d)=(d+1)(2C+1)^{d+1}d.
$$

The theorem `small_support_count` applies the explicit Hermite estimate separately in each degree from zero through $d$. Every discriminant divides $N$ in absolute value. The same coefficient box works for each degree, including the empty degree-zero family. The theorem `wild_cost_le` proves $W(d) \le 2^{2^{(d+4)^4}}$.

This uniform estimate allows $W(d)$ extra generators in a coset count. The lemma `wild_factorial_cost` absorbs their contribution and the small-prime factor from the prime support estimate together. For positive $d,m$, `wild_factorial_pow_le_five` bounds $(d!)^{W(d)+\omega(m)}$ by the prescribed five-exponential constant times $m^{1/(g+1)}$ for every natural $g$. Here $\omega(m)$ counts distinct prime factors. The [verification script](../scripts/verify_achievements.py) checks the integer bounds on the degree slices and the binary exponent estimates.

---

## Common Galois overfields with controlled ramification

Every finite family of number fields inside the algebraic closure of $\mathbb Q$ lies in one finite Galois extension $E$ in which each ramified prime already ramifies in a member of the family. If the Galois groups of all the normal closures are 2-groups, the Galois group of $E$ is also a 2-group.

[CommonClosure.lean](../ArithmeticJets/CommonClosure.lean) uses inertia to prove `prime_dvd_discr_normalClosure` and `prime_dvd_discr_sup`. At an unramified prime, reducing embeddings modulo a prime upstairs distinguishes the embeddings, so inertia fixes every generator. The restriction map into the product of the two Galois groups gives `isPGroup_sup`. Induction starting with $\mathbb Q$ gives `exists_common_normal_closure`. The [verification suite](../scripts/verify_achievements.py) checks the prime support of the third quadratic subfield of a biquadratic extension, including the prime $2$.

---

## An explicit Hermite count in each degree

[ExplicitHermite.lean](../ArithmeticJets/ExplicitHermite.lean) bounds the number of degree $d$ subfields of a fixed algebraic closure of $\mathbb{Q}$ with absolute discriminant at most $N$. Put $B=N2^d+2$ and $C=2^dB^d$. The theorem `ncard_discr_le` proves finiteness and the upper bound $d(2C+1)^{d+1}$. Conjugate subfields are counted separately.

The Minkowski argument in `minkowski_le_degree_bound` and `exists_small_primitive` produces an integral primitive element whose conjugates have absolute value at most $B$. The extra unit of radius covers complex places. The lemma `bounded_generator_of_primitive` bounds each integer coefficient of its minimal polynomial by $C$. Then `ncard_of_bounded_generators` counts coefficient vectors and at most $d$ roots of each polynomial. A root determines one subfield.

Write $T_j$ for $j$ iterations of $x \mapsto 2^x$ and put $b=2^{7(d+4)^4}(g+1)^6$. For $m \le T_4(b)$ and $N=m^{2d^2}$, `hermite_cost` and `ncard_discr_le_tower` bound the count by $T_5(b)$. The polynomial estimate alone does not give the desired small exponent for arbitrarily large moduli. The [verification suite](../scripts/verify_achievements.py) checks coefficient counts, root multiplicities and the exponent comparison with integer arithmetic.

---

## The remaining range for prescribed ramification

Put $b=2^{7(d+4)^4}(g+1)^6$ and let $T_j$ denote $j$ iterations of $x \mapsto 2^x$. For every degree $d$ and precision parameter $g$, the number of degree $d$ subfields of $\overline{\mathbb Q}$ ramified only at primes dividing $m$ is at most $T_5(b)m^{1/(g+1)}$ whenever $1 \le m \le T_4(b)$.

In [AboveTower.lean](../ArithmeticJets/AboveTower.lean), `unramified_below_tower` places all these fields inside the Hermite count with discriminant cutoff $m^{2d^2}$. The Hermite bound already fits inside $T_5(b)$, and the remaining factor is at least one.

The theorem `statement_iff_above_tower` combines this with the quadratic count and the reduction to squarefree moduli. The ten original bounds are together equivalent to the same numerical inequality restricted to $d \ge 3$ and squarefree $m > T_4(b)$. This restricted inequality remains open. The [verification suite](../scripts/verify_achievements.py) checks the endpoints on small tower inputs and tests reduction to the radical.

---

## Adelic Newton–Archimedean Transition Boxes, Asymptotic Cancellation, and Critical Height Collapse

In [AdelicTransitionHeights.lean](../ArithmeticJets/AdelicTransitionHeights.lean), complementing the
scalar Arakelov–Harder–Narasimhan slope lemmas in [Achievements.lean](../Achievements.lean)
(`ArakelovBostSlopes`) and the LCM divisibility bounds in
[SimultaneousMinima.lean](../ArithmeticJets/SimultaneousMinima.lean), we formalize discrete
Newton-lattice box counting, exact and asymptotic Archimedean volume cancellation, and critical
even-cardinality / single-unit height collapse:

1. **Discrete `D × n` Adelic Newton Lattice Boxes and Exact / Asymptotic Archimedean Cancellation:**
   - For rank $n \ge 1$, positive finite-place moduli $M_j > 0$ ($j \in \mathrm{Fin}\; D$), and real
     polynomial ball scales $V_k > 0$, `adelicTransitionHeight` defines
     $T_j = M_j^{1/n} V_j / V_{j+1}$ satisfying $T_j^n = M_j (V_j / V_{j+1})^n$
     (`adelicTransitionHeight_pow`) and $(T_j^{(1)} / T_j^{(0)})^n = M_1(j) / M_0(j)$
     (`adelicTransitionHeight_ratio_pow`).
   - For $H \ge 0$ and $T_j > 0$, the discrete lattice box `adelicNewtonBox n T H` characterizes
     multi-coordinate tuples $`c : \mathrm{Fin}\; D \to \mathrm{Fin}\; n \to \mathbb{Z}`$ satisfying
     $`\lvert c_{j,i} \rvert T_j \le H`$ (`mem_adelicNewtonBox_iff`), with exact cardinality
     $`\prod_{j} (2\lfloor H / T_j\rfloor_+ + 1)^n`$ (`card_adelicNewtonBox`, where
     $`\lfloor H / T_j \rfloor_+ = \lfloor H / T_j \rfloor`$ for $H \ge 0$ and $T_j > 0$), sandwiched between the piecewise-linear profile
     $`\mathrm{adelicLogProfile}(n, T, H) = n \sum_j \max(0, \log(H / T_j))`$ (with **zero** lower
     error) and $+ n \cdot \#\{j : T_j \le H\} \log 3 \le + n D \log 3$
     (`adelicNewtonBox_log_card_active_sandwich`, `adelicNewtonBox_log_card_sandwich`), with
     quantized chamber slopes $0, n, 2n, \dots, D n$ (`adelicLogProfile_chamber_eq`,
     `adelicLogProfile_chamber_diff`).
   - Above $`\max_j(T_j^{(0)}, T_j^{(1)})`$, differencing two congruence filtrations sharing $V$
     cancels $V$ and $H$ identically (`adelicLogProfile_archimedean_cancellation`), traps the
     discrete log-ratio within $\pm n D \log 3$ (`adelicNewtonBox_log_ratio_bound`), traps the
     multiplicative box ratio within $`\prod_j \bigl((1 \pm T_j^{(0)} / (2H)) / (1 \mp T_j^{(1)} / (2H))\bigr)^n`$
     of $`\prod_j (M_1(j) / M_0(j))`$ (`adelicNewtonBox_ratio_multiplicative_sandwich`), and converges
     to $`\prod_j (M_1(j) / M_0(j))`$ as $H \to \infty$ (`tendsto_adelicNewtonBox_card_ratio`).

2. **Prescribed Height Caps Realizing Even Cardinalities $2m$ and Single-Unit Height Collapse:**
   - Using the Newton forward-difference bijection (`newtonSeq_newtonEval`, `newtonEval_newtonSeq`)
     and the exact $\mathbb{Q}[X]$ finite-support characterization
     (`isPolynomialJet_iff_eventually_zero`), `IsDividedCongruenceJet` requires
     $`\mathrm{jetMod}(r) \mid (\Delta^r f)(x)`$ for all $r \ge 1$ and $x \in \mathbb{N}$, where
     $\mathrm{jetMod}(0) = 1$, $\mathrm{jetMod}(1) = 4$, and
     $`\mathrm{jetMod}(r) = r \cdot 2^{4r + 10} \cdot \mathrm{jetMod}(r - 1)`$ for $r \ge 2$.
     While $r! \mid \mathrm{jetMod}(r)$ and $\mathrm{lcm}(1, \dots, r) \mid \mathrm{jetMod}(r)$
     (`lcmUpTo_dvd_jetMod`, `isDividedCongruenceJet_imp_congruencePreserving`), this super-exponential
     modulus condition is strictly stronger than ordinary congruence preservation.
   - For $m \ge 1$, `criticalHeightCap m` is a prescribed monotone nondecreasing integer height cap
     constructed directly from the target branch family `branchJet m` — namely
     $`\mathrm{criticalHeightCap}(m, r) = r`$ for $`r < 2(m + 1)`$ and
     $`\max(\lvert\mathrm{branchJet}(m, 1, r)\rvert,\, \lvert\mathrm{branchJet}(m, m, r)\rvert)`$
     for $`r \ge 2(m + 1)`$, with `criticalHeightCap 0 r` defined as
     $`\mathrm{criticalHeightCap}(1, r) - 1`$ in $\mathbb{N}$ truncated subtraction
     (`monotone_criticalHeightCap`, `prefix_bound_iff_pointwise_bound`). For every $m \in \mathbb{N}$,
     this prescribed cap realizes **exact finite even cardinality $2m$** ($0, 2, 4, 6, \dots$) of
     nonpolynomial jets in `IsDividedCongruenceJet` vanishing at $0$
     (`criticalNonpolyJetSet_eq_evenCardJetFinset`, `natCard_criticalNonpolyJetSet`). In particular,
     `single_unit_height_collapse` proves that $`H_1 = \mathrm{criticalHeightCap}\; 1`$ ($`H_1(r) \ge 1`$
     for $r \ge 1$) admits **exactly two** nonpolynomial solutions $\{f_\ast, -f_\ast\}$ in
     `IsDividedCongruenceJet` with $f(0) = 0$, whereas the reduced cap
     $`\mathrm{criticalHeightCap}(0, r) = H_1(r) - 1`$ admits **zero** nonpolynomial solutions
     (`eq_zero_of_le_criticalHeightCap_zero`).

- **Lean 4 Kernel Declarations:** `ArithmeticJets.AdelicTransitionHeights.adelicTransitionHeight_pow`, `ArithmeticJets.AdelicTransitionHeights.adelicTransitionHeight_ratio_pow`, `ArithmeticJets.AdelicTransitionHeights.card_adelicNewtonBox`, `ArithmeticJets.AdelicTransitionHeights.adelicNewtonBox_log_card_active_sandwich`, `ArithmeticJets.AdelicTransitionHeights.adelicNewtonBox_log_card_sandwich`, `ArithmeticJets.AdelicTransitionHeights.adelicLogProfile_chamber_eq`, `ArithmeticJets.AdelicTransitionHeights.adelicLogProfile_chamber_diff`, `ArithmeticJets.AdelicTransitionHeights.adelicLogProfile_archimedean_cancellation`, `ArithmeticJets.AdelicTransitionHeights.adelicNewtonBox_log_ratio_bound`, `ArithmeticJets.AdelicTransitionHeights.adelicNewtonBox_ratio_multiplicative_sandwich`, `ArithmeticJets.AdelicTransitionHeights.tendsto_adelicNewtonBox_card_ratio`, `ArithmeticJets.AdelicTransitionHeights.newtonSeq_newtonEval`, `ArithmeticJets.AdelicTransitionHeights.newtonEval_newtonSeq`, `ArithmeticJets.AdelicTransitionHeights.isPolynomialJet_iff_eventually_zero`, `ArithmeticJets.AdelicTransitionHeights.lcmUpTo_dvd_jetMod`, `ArithmeticJets.AdelicTransitionHeights.isDividedCongruenceJet_iff_newtonSeq`, `ArithmeticJets.AdelicTransitionHeights.isDividedCongruenceJet_imp_congruencePreserving`, `ArithmeticJets.AdelicTransitionHeights.card_evenCardJetFinset`, `ArithmeticJets.AdelicTransitionHeights.monotone_criticalHeightCap`, `ArithmeticJets.AdelicTransitionHeights.prefix_bound_iff_pointwise_bound`, `ArithmeticJets.AdelicTransitionHeights.eq_zero_of_le_criticalHeightCap_zero`, `ArithmeticJets.AdelicTransitionHeights.criticalNonpolyJetSet_eq_evenCardJetFinset`, `ArithmeticJets.AdelicTransitionHeights.natCard_criticalNonpolyJetSet`, `ArithmeticJets.AdelicTransitionHeights.single_unit_height_collapse`
- **Executable CI Verification:** [`scripts/verify_adelic_transition_heights.py`](../scripts/verify_adelic_transition_heights.py) checks discrete `D × n` lattice-box enumeration, active-threshold sandwiches, quantized chamber slopes, exact and asymptotic Archimedean volume cancellation across distinct real ball scales, a finite-prefix arbitrary-precision integer backtracking check up to Newton degree $`2(m + 1) + 6`$ (treating a nonzero terminal Newton coefficient as the finite proxy for nonpolynomiality) for even cardinalities $2m$ ($0 \le m \le 5$) and $H_1$ vs $H_1 - 1$, and exact 1-to-1 `AuditAxioms.lean` coverage across all 100 propositions.

---

## Local indices at discriminant primes

Let $D$ be the absolute discriminant of a number field $K$. For every prime $p$ dividing $D$, [the local index theorem](../ArithmeticJets/LocalIndex.lean) gives an automorphism of the algebraic closure whose action on the embeddings of $K$ has index between $1$ and $v_p(D)$, inclusive. The index sums $n-1$ over cycles of length $n$.

Inertia in the normal closure moves an embedding but preserves its reduction. Each cycle therefore contributes at most one distinct row to the reduced embedding matrix. The trace matrix is its Gram matrix, so its rank drops by at least the permutation index. The integral cokernel maps onto the reduced cokernel, which contributes a factor of $p$ to the determinant for each lost dimension. This argument includes wild ramification.

Consequently, a lower bound $a$ on every positive index implies $\mathrm{rad}(D)^a \le D$. The global counting estimate for prescribed ramification still needs a proof.

- **Lean 4 Kernel Declarations:** `exists_index_le_discr`, `exists_inertia_on_embeddings`, `card_image_add_perm_index_le`, `trace_rank_le_mod_prime`, `pow_corank_dvd_det`
- The [verification suite](../scripts/verify_achievements.py) checks the rank loss on integral trace matrices for quadratic and cubic fields.

---

## Cube classes over one ideal remainder

Fix a nonzero integral ideal $D$ of a number field $K$. Consider the classes in $K^\times/(K^\times)^3$ admitting a nonzero integral representative $a$ with $(a)=J^3 D$ for some integral ideal $J$. The theorem `card_fixed_remainder` in [CubicClassFibers.lean](../ArithmeticJets/CubicClassFibers.lean) proves finiteness and bounds their number by

$$
|\mathrm{Cl}(K)[3]|\cdot 3^{[K:\mathbb Q]}.
$$

The ideal class of $J$ is a cube root of the inverse class of $D$. Dividing by any one such root embeds these labels into the three-torsion subgroup. For the same label, clearing principal factors shows that the generators differ by an integral unit times a field cube. The theorem `unit_cube_card` reduces the exponents of a torsion generator and the fundamental units modulo three using Dirichlet's unit theorem.

The [verification script](../scripts/verify_achievements.py) enumerates cubing fibers in finite abelian groups and checks the unit counts for degree-one through degree-four signatures. The size of class-group three-torsion remains an explicit input.

---

## Fields whose normal closures have 2-power degree

For $d,m>0$, the number of degree $d$ fields in $\overline{\mathbb Q}$ ramified only at prime divisors of $m$ and whose normal closures have 2-power degree is at most $(d!)^{1+\omega(m)}$. Here $\omega(m)$ counts distinct prime divisors. This proves the original prescribed-ramification bound for this family in every degree, including non-Galois fields. The hypothesis on the normal closure is stronger than asking that $d$ be a power of two.

[TwoFieldCount.lean](../ArithmeticJets/TwoFieldCount.lean) embeds the finite family in a single Galois 2-extension with the same restriction on ramification. The equivalence `subfieldsEquivIndex` gives `finite_subfields_le` and `ncard_subfields_eq_index`, counting conjugate subfields separately. Discriminant divisibility and the quadratic bound give `ncard_quadratic_le_of_support`. The resulting limit on the number of index-two subgroups gives `two_group_field_count` via the subgroup bound.

For each prime $p \ge (d!)^{2(g+1)}$, the factor $d!$ is at most $p^{1/(2(g+1))}$. The lemmas `factorial_small_prime_cost` and `factorial_pow_le_five` absorb the other factors into the original fivefold tower. The theorem `unramified_two_group` concludes the estimate. The [verification suite](../scripts/verify_achievements.py) counts intermediate fields in multiquadratic examples and checks the prime split with integer powers.

---

## Counting quadratic fields by ramification

For $m\ge 1$, at most $2\cdot 2^{\omega(m)}$ quadratic subfields of $\overline{\mathbb Q}$ ramify only at primes dividing $m$, where $\omega(m)$ counts distinct prime factors. The [Lean proof](../ArithmeticJets/QuadraticCounting.lean) works with the actual subfields inside the fixed algebraic closure.

For an integral basis $b_0,b_1$, the element $b_0\mathrm{Tr}(b_1)-b_1\mathrm{Tr}(b_0)$ has opposite nonzero images under the two embeddings. Its square is the signed discriminant, so it generates the field. Removing square factors leaves a sign and a subset of the primes dividing $m$. The two choices of square root generate the same field.

For any $g\ge 0$, each prime $p\ge 2^{g+1}$ contributes a factor $2\le p^{1/(g+1)}$. The five-exponential constant covers the sign and every smaller prime. Degrees zero and one contribute at most one field for each fixed degree. Thus the original prescribed-ramification estimate holds through degree two, and only degrees at least three remain.

- **Lean declarations** include `exists_quadratic_generator`, `exists_signed_squarefree`, `quadratic_count`, `quadratic_support_bound`, `unramified_of_degree_le_two` and `unramified_iff_degree_ge_three`.
- The [verification suite](../scripts/verify_achievements.py) checks signed quadratic discriminants, including negative values and powers of two, and the large-prime cutoff.

---

## Counting fields with tame nilpotent normal closure

For positive $d$ and $m$, consider degree $d$ subfields of $\overline{\mathbb Q}$ ramified only at primes dividing $m$. If the normal closure of each field is tame at every finite prime and has nilpotent Galois group, the number of fields is at most $(d!)^{\omega(m)}$. Here $\omega(m)$ counts distinct prime divisors. We count conjugate fields separately.

[NilpotentCount.lean](../ArithmeticJets/NilpotentCount.lean) defines tameness by the local ramification indices. The theorem `tame_iff_inertia` translates it to inertia orders. Restriction to both factors embeds the inertia group of a compositum into a product of inertia groups at contracted primes. The divisibility in `inertia_card_sup_dvd` thus proves `tame_sup`. Likewise `isNilpotent_sup` follows by restriction of the full Galois groups. The induction in `exists_common_tame_nilpotent` produces one common tame nilpotent Galois overfield without adding ramified primes.

Tame inertia is cyclic. In the nilpotent case one generator per ramified rational prime suffices by `generators_le_support`. The coset action then bounds the number of index $d$ subgroups, and Galois correspondence gives `ncard_tame_subfields_le`. Applying this to the finite family above proves `tame_nilpotent_field_count`. The theorem `unramified_tame_nilpotent` deduces the original five-exponential estimate for this family in all degrees. The general estimate remains open.

The [verification script](../scripts/verify_achievements.py) checks all subfields and pairs of subfields for cyclotomic conductors 1, 9, 21, 63 and 105. At conductor 21 the prime 3 divides the group order 12 but the ramification index at 3 is only 2. At conductor 9 that index is 6, so the full field is wild.

---

## Ideal cubes with prescribed exceptional primes

In a Dedekind domain, suppose a nonzero ideal $I$ has multiplicity divisible by three at every maximal ideal outside a finite set $S$. The theorem `ideal_cube_remainder` in [CubicIdealFactors.lean](../ArithmeticJets/CubicIdealFactors.lean) gives

$$
I=J^3\prod_{P\in S}P^{r_P},\qquad 0\le r_P<3.
$$

For a number field $K$, let $S$ consist of the primes above three. The identity $\sum_{P\mid 3}e_P f_P=[K:\mathbb Q]$ gives $|S|\le [K:\mathbb Q]$. Thus `ideal_cube_cover` supplies a single set of at most $3^{[K:\mathbb Q]}$ remainders for all such ideals. In absolute degree at most four, this gives at most 81 possible remainders. Counting the cube classes of elements with a fixed ideal remainder is a separate step.

The [verification script](../scripts/verify_achievements.py) multiplies ideals as integer lattices in $\mathbb Z[\sqrt d]$ for $d=-1,-2,-5,-6$. It checks the inert, split and ramified cases at three, including the split case in the nonprincipal ideal domain $\mathbb Z[\sqrt{-5}]$.

---

## Generation by finite-prime inertia

Let $E/\mathbb Q$ be a finite Galois extension. Its inertia groups at finite primes generate the full Galois group. Choosing one prime of $E$ above each rational prime dividing the discriminant gives normal generation. When the Galois group is nilpotent, the selected groups already generate it. If each selected inertia group is cyclic, the Galois group therefore has a generating set of size at most the number of distinct discriminant primes.

[InertiaGeneration.lean](../ArithmeticJets/InertiaGeneration.lean) proves `ramificationIdx_eq_one_of_inertia_le` by comparing the inertia orders over the rationals and over the fixed field of a subgroup containing inertia. The tower formula forces the intervening ramification index to be one. If the subgroup contains all inertia groups, Minkowski's discriminant bound forces its fixed field to equal $\mathbb Q$, giving `eq_top_of_inertia_le`.

Conjugacy gives `inertia_le_of_liesOver` and `eq_top_of_normal_of_inertia`. Every maximal subgroup of a finite nilpotent group is normal. Applying `eq_top_of_normal_overgroups` gives `eq_top_of_nilpotent_of_inertia` and then `exists_generators_of_cyclic_inertia`. Cyclicity of the inertia groups is an explicit hypothesis of the last result. The [verification suite](../scripts/verify_achievements.py) checks examples from cyclotomic fields and compares normal and ordinary generation in two dihedral groups.

---

## 1. Arakelov / Bost–Harder–Narasimhan Characterization of Jet Transition Heights & Two-Species Volume Cancellation

- **Context & Problem Solved:** Earlier treatments introduced the polynomial-jet transition heights $`T_j = (N I_j)^{1/n} V_{j-1, N} / V_{j, N}`$ and $`U_j = Q_j (\sqrt{\lvert\Delta_K\rvert}\, N I_j)^{1/n}`$ as ad-hoc combinatorial thresholds governing lattice counts $`C_{\mathcal{L}}(N, H)`$. We identify these transitions intrinsically in Arakelov geometry as the successive Bost–Harder–Narasimhan slopes of the filtered adelic jet bundle $`\overline{\mathcal{P}_{\le 2d}}`$, explaining simultaneously why the transition piece is piecewise-linear with slopes $0, n, 2n, \ldots$ and why comparing two congruence species cancels all archimedean Newton volumes identically.
- **Mathematical Statement:** For a number field $K$ of degree $n = [K : \mathbb{Q}]$, Euclidean Newton box volumes $`V_j = V_{j, N} > 0`$, and ideal norms $`M_j = N I_j > 0`$, define the convex-body Arakelov degree

  ```math
  \hat{\deg}_{\mathrm{box}}(\overline{\mathcal{P}_{\le j}}) = n\log V_j - \sum_{m=1}^j \log M_m.
  ```

  Then:
  1. The $j$-th successive Arakelov slope $`\hat{\mu}_j = \frac{1}{n}(\hat{\deg}_{\mathrm{box}}(\overline{\mathcal{P}_{\le j}}) - \hat{\deg}_{\mathrm{box}}(\overline{\mathcal{P}_{\le j-1}}))`$ equals $`-\log T_j`$, and telescoping yields $`\hat{\deg}_{\mathrm{box}}(\overline{\mathcal{P}_{\le k}}) - n\log V_0 = -n\sum_{j=1}^k \log T_j`$.
  2. Since $`\hat{\mu}_j - \hat{\mu}_{j+1} = \log(T_{j+1}/T_j) \ge \log d + O(1) > 0`$, $`0 \subset \mathcal{P}_{\le 1} \subset \cdots \subset \mathcal{P}_{\le 2d}`$ is the canonical Bost–Harder–Narasimhan filtration; for $`t_j = \log T_j`$ and $`t_j \le h \le t_{j+1}`$, the twisted Harder–Narasimhan polygon $`n\sum_{i=1}^k \max(0, h - t_i) = j n h - n\sum_{i=1}^j t_i`$ equals $`\log C_{\mathcal{L}}(N, e^h) + O_K(1)`$ with exact slope $j n$.
  3. For any two congruence species $`M_{0, j}, M_{1, j}`$ sharing the archimedean metric $`V_j`$, once $`h \ge \max(\log T_{0, j}, \log T_{1, j})`$ on $1 \le j \le k$, the difference of their Harder–Narasimhan polygons cancels $`V_0, \ldots, V_k`$ identically and equals $`\sum_{j=1}^k (\log M_{1, j} - \log M_{0, j})`$ (up to sign convention on log-index).
- **Proof Idea:** Exact algebraic telescoping of $`\log(V_j / V_{j-1}) - \frac{1}{n}\log M_j = -\log(M_j^{1/n} V_{j-1}/V_j)`$, partitioned summation of $`\max(0, h - t_i)`$ across $i \le j$ vs. $i > j$, and cancellation of $`\log(V_{j-1}/V_j)`$ between two species sharing $V$.
- **Lean 4 Kernel Declarations:** `arakelovDegree`, `transitionHeight`, `arakelov_slope_eq_neg_log_transition`, `arakelov_degree_telescopes`, `harder_narasimhan_polygon_piecewise_slope`, `arakelov_two_species_volume_cancellation`
- **Executable CI Verification:** `verify_achievement_1_arakelov` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §6.1, Theorem 6.1(a)

---

## Iterated Buium–Frobenius Wronskian GCD tower and coordinatewise Frobenius subring index

For every prime $`p`$ (including $`p = 2`$) and distinct integers $`x \ne y`$ with $`p \mid (x - y)`$, the [iterated Buium–Frobenius tower](../ArithmeticJets/IteratedFrobeniusTower.lean) proves $`p^{v_p(x - y) + 1} \mid (x^p - y^p)`$, the congruence $`\delta_p(x) - \delta_p(y) \equiv (x - y) / p \ (\mathrm{mod}\ p^{v_p(x - y)})`$ for $`\delta_p(x) = (x - x^p) / p`$, and the exact $`r`$-fold multiplicity-stripping law

$$
v_p\bigl(\delta_p^{[r]}(x) - \delta_p^{[r]}(y)\bigr) = v_p(x - y) - r \qquad \bigl(0 \le r \le v_p(x - y)\bigr),
$$

together with coprime valuation preservation $`q^e \mid (\delta_p^{[r]}(x) - \delta_p^{[r]}(y))`$ for primes $`q \ne p`$ and the exact local GCD $`\gcd(n, \delta_p(n)) = \lvert n\rvert / p`$ whenever $`p \mid n`$ and $`n \ne 0`$.

Applying this local multiplicity stripping across all three pairwise-coprime branches of a primitive positive triple $`a + b = c`$ (`Nat.Coprime a b`, $`a, b > 0`$) proves that for every prime $`p \mid abc`$ and $`1 \le r \le v_p(abc)`$, the arithmetic Wronskian $`W(\delta_p^{[r]}, a, c) = c\,\delta_p^{[r]}(a) - a\,\delta_p^{[r]}(c)`$ is nonzero with $`v_p\bigl(W(\delta_p^{[r]}, a, c)\bigr) = v_p(abc) - r`$ and $`q^{v_q(abc)} \mid W(\delta_p^{[r]}, a, c)`$ for every prime $`q \ne p`$. Because $`2 \mid abc`$ unconditionally and $`2\,W(\delta_2, a, c) = abc`$ eliminates all extraneous prime factors (whereas taking only the top slice $`r = \min(m, v_p(abc))`$ without $`r = 1`$ admits extraneous prime $`7`$ at $`(a, b, c) = (5, 4, 9)`$, $`m = 2`$), the cumulative level-$`m`$ ($`m \ge 1`$) Wronskian GCD satisfies

$$
\gcd_{p \mid abc,\, 1 \le r \le \min(m, v_p(abc))} \bigl\lvert W(\delta_p^{[r]}, a, c)\bigr\rvert = \prod_{p \mid abc} p^{\max(0, v_p(abc) - m)} = \mathrm{stripMult}(m, abc),
$$

specializing at $`m = 1`$ to $`abc / \mathrm{rad}(abc)`$ and reaching $`1`$ if and only if $`\max_{p \mid abc} v_p(abc) \le m`$.

On the subring side, let $`A_0(0, a, c) \subseteq \mathbb{Z}^3`$ be the subring generated by $`(0, a, c)`$ and let $`A_{m+1}(0, a, c)`$ be the subring generated by $`A_m(0, a, c)`$ together with all coordinatewise Buium images $`(\delta_p(w_0), \delta_p(w_1), \delta_p(w_2))`$ for primes $`p`$ and $`w \in A_m(0, a, c)`$. Proving the 4-generator basis theorem and Chinese Remainder Theorem surjectivity onto $`(\mathbb{Z} / A\mathbb{Z}) \times (\mathbb{Z} / B\mathbb{Z}) \times (\mathbb{Z} / C\mathbb{Z})`$ for pairwise-coprime congruence subrings $`\mathcal{C}(A, B, C)`$ establishes by induction on $`m \ge 0`$ that $`A_m(0, a, c) = \mathcal{C}\bigl(\mathrm{stripMult}(m, a), \mathrm{stripMult}(m, b), \mathrm{stripMult}(m, c)\bigr)`$ has exact additive subgroup index

$$
\bigl[\mathbb{Z}^3 : A_m(0, a, c)\bigr] = \mathrm{stripMult}(m, abc),
$$

identifying the $`m`$-th iterated Frobenius–Wronskian GCD with $`\bigl[\mathbb{Z}^3 : A_m(0, a, c)\bigr]`$ for every $`m \ge 1`$.

- **Lean 4 Kernel Declarations:** `ArithmeticJets.IteratedFrobeniusTower.factorization_eq_padicValNat`, `ArithmeticJets.IteratedFrobeniusTower.iter_buiumDeriv_zero`, `ArithmeticJets.IteratedFrobeniusTower.pow_padicValNat_succ_dvd_pow_sub_pow`, `ArithmeticJets.IteratedFrobeniusTower.buiumDeriv_sub_modEq_div`, `ArithmeticJets.IteratedFrobeniusTower.padicValNat_buiumDeriv_sub`, `ArithmeticJets.IteratedFrobeniusTower.padicValNat_iter_buiumDeriv_sub`, `ArithmeticJets.IteratedFrobeniusTower.coprime_pow_dvd_iter_buiumDeriv_sub`, `ArithmeticJets.IteratedFrobeniusTower.self_dvd_buiumDeriv_of_not_dvd`, `ArithmeticJets.IteratedFrobeniusTower.int_gcd_self_buiumDeriv`, `ArithmeticJets.IteratedFrobeniusTower.stripMult`, `ArithmeticJets.IteratedFrobeniusTower.stripMult_zero`, `ArithmeticJets.IteratedFrobeniusTower.stripMult_one`, `ArithmeticJets.IteratedFrobeniusTower.stripMult_add`, `ArithmeticJets.IteratedFrobeniusTower.stripMult_mul_of_coprime`, `ArithmeticJets.IteratedFrobeniusTower.stripMult_eq_one_iff`, `ArithmeticJets.IteratedFrobeniusTower.iter_buium_wronskian_local`, `ArithmeticJets.IteratedFrobeniusTower.two_mul_wronskian_buiumDeriv_two`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerPairs`, `ArithmeticJets.IteratedFrobeniusTower.iterated_frobenius_wronskian_gcd`, `ArithmeticJets.IteratedFrobeniusTower.level_one_frobenius_wronskian_gcd`, `ArithmeticJets.IteratedFrobeniusTower.iterated_frobenius_wronskian_gcd_eq_one_iff`, `ArithmeticJets.IteratedFrobeniusTower.coordBuium`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring`, `ArithmeticJets.IteratedFrobeniusTower.congruenceTripleSubring`, `ArithmeticJets.IteratedFrobeniusTower.congruenceTripleSubring_le_of_gens_mem`, `ArithmeticJets.IteratedFrobeniusTower.congruenceTripleSubring_eq_closure_gens`, `ArithmeticJets.IteratedFrobeniusTower.congruenceTripleSubring_index`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring_zero`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring_eq_congruenceTripleSubring`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring_index`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring_index_zero`, `ArithmeticJets.IteratedFrobeniusTower.frobeniusTowerSubring_index_one`, `ArithmeticJets.IteratedFrobeniusTower.iterated_frobenius_wronskian_gcd_eq_tower_index`
- **Executable Verification:** [`scripts/verify_iterated_frobenius_tower.py`](../scripts/verify_iterated_frobenius_tower.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)) checks iterated Buium multiplicity stripping across primes including $`p = 2`$, negative sharpness witnesses ($`r > v_p(x - y)`$, non-coprime $`(3, 3, 6)`$, and top-slice-only extraneous prime $`7`$ at $`(5, 4, 9)`$, $`m = 2`$), $`3 \times 3`$ Hermite normal form lattice equality and additive index across $`A_m(0, a, c)`$, and exact 1-to-1 `AuditAxioms.lean` `#print axioms` coverage.

---

## 2. Complete Resolution of Open Question 2: Basis Oscillation in $\mathbb{Q}(\sqrt{101})$ & Gassmann Prime Asymmetry

- **Context & Problem Solved:** Open Question 2 of `Jet-extensions.tex` (§8.3) asked whether for arithmetically equivalent number fields $`\zeta_K = \zeta_{K'}`$ equipped with fixed integral bases $\mathcal{B}, \mathcal{B}'$ of $`\mathcal{O}_K, \mathcal{O}_{K'}`$, the bounded polynomial-jet count ratio $`C_{K, \mathcal{B}}(d) / C_{K', \mathcal{B}'}(d)`$ converges to $1$ as $d \to \infty$. We resolve this completely with a sharp asymptotic dichotomy: the ratio converges to $1$ outside the critical window $`w_d \asymp s_r`$, **but fails to converge to $1$ inside the critical window even for two unimodularly equivalent integral bases of the same field $K = \mathbb{Q}(\sqrt{101})$**.
- **Mathematical Statement:**
  1. **Convergence Outside the Critical Window:** Writing $r = r(d)$, $`s_r = (N I_r)^{1/n}`$, and Zolotarev width $`w_d = w(H(d), r)`$, $`C_{K, \mathcal{B}}(d) / C_{K', \mathcal{B}'}(d) \to 1`$ along every subsequence with $`w_d / s_r \to 0`$ (where only $t = 0$ survives) or $`w_d / s_r \to \infty`$ with $`u_{r+1} = 0`$ (where Voronoi-cell Fubini integration recovers the $`\mathrm{GL}_n(\mathbb{Z})`$-invariant covolume $`N I_r`$).
  2. **$`10\times`$ Unimodular Minimum Separation & $> 1.48$ Count Oscillation in $\mathbb{Q}(\sqrt{101})$:** Let $K = \mathbb{Q}(\sqrt{101})$ with $`\mathfrak{p}_{101} = (\sqrt{101})`$, $`\mathcal{B}_0 = (1, 50 + \frac{1+\sqrt{101}}{2})`$, and $`\mathcal{B}_1 = \mathcal{B}_0 A^{-1}`$ for $`A = \bigl(\begin{smallmatrix}101 & 10\\ 10 & 1\end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{Z})`$ ($\det A = 1$). Whenever $`v_{\mathfrak{p}_{101}}(I_r)`$ is odd, $`I_r(\mathcal{B}_0) = m_r((101\mathbb{Z}) \times \mathbb{Z})`$ has $\ell^\infty$-minimum $`m_r`$ at $`(0, \pm m_r)`$, whereas $`I_r(\mathcal{B}_1) = m_r\{(y_1, y_2) \in \mathbb{Z}^2 : 101 \mid (y_1 - 10 y_2)\}`$ has $\ell^\infty$-minimum $`\mathbf{10 m_r}`$ at $`(\pm 10 m_r, \pm m_r)`$. Consequently, for every $d$ with $`v_{\mathfrak{p}_{101}}(I_r)`$ odd and $`w_d / m_r \in [1.8, 2.0]`$ (over $1500$ explicit integers $d \in [10500, 400000]$):

     ```math
     \frac{C_{K, \mathcal{B}_0}(d)}{C_{K, \mathcal{B}_1}(d)} \ge \big(1 - O(d^{-1/2})\big)\frac{1 + 2e^{-1}}{1 + \sum_{k=1}^\infty (2k+3)^2 e^{-5k}} > 1.48 > 1.
     ```

  3. **Gassmann Mixed-Degree Prime Asymmetry:** For every non-isomorphic pair $K \not\simeq K'$ with $`\zeta_K = \zeta_{K'}`$ (such as the degree-7 $`\mathrm{GL}_3(\mathbb{F}_2)`$ point/hyperplane fields), non-normality of $\mathrm{Gal}(\widetilde{K}/K')$ produces positive-density primes splitting with mixed inertia degrees $(1, f)$ ($f \ge 2$), forcing $`v_{\mathfrak{p}_1}(I_r) - v_{\mathfrak{p}_2}(I_r) \to +\infty`$ as $r \to \infty$.
- **Proof Idea:** If $`(y_1, y_2) \in L_1 \setminus \{(0, 0)\}`$ had $`\max(\lvert y_1\rvert, \lvert y_2\rvert) \le 9`$, then $`\lvert y_1 - 10 y_2\rvert \le 9 + 90 = 99 < 101`$, so $`101 \mid (y_1 - 10 y_2)`$ forces $`y_1 = 10 y_2`$, whence $`\lvert 10 y_2\rvert \le 9 \implies y_2 = y_1 = 0`$, contradiction. This $10\times$ gap suppresses all nonzero $`\mathcal{B}_1`$-lattice contributions by $e^{-5}$ while $`(0, \pm m_r)`$ boosts $`\mathcal{B}_0`$ by $2e^{-1}$.
- **Lean 4 Kernel Declarations:** `q101_unimodular_det`, `q101_unimodular_inv`, `q101_L1_iff_mod101`, `q101_basis0_min_sup_norm_one`, `q101_basis1_min_sup_norm_ten`
- **Executable CI Verification:** `verify_achievement_2_q101_and_gassmann` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §5, Theorem 5.1(c)

---

## Sampled Arithmetic Jet Growth, Zero-Prefix Binomial Minima, & Sparse Mahler Series

In [SampledGrowth.lean](../ArithmeticJets/SampledGrowth.lean), the algebraic modulus characterizations, degree-restricted zero-prefix binomial minima, and constructive sparse Mahler series of [the sampling supplement](SampledGrowth.tex) are formalized:

- **Exact Moduli & Even-Level LCM Identity:** For $`a \ge 1`$, Frobenius binomial periodicity modulo $`p`$ shows that a single Newton term $`u \binom{x}{d}`$ satisfies $`p \mid u\bigl(\binom{x + p^a}{d} - \binom{x}{d}\bigr)`$ across all primes $`p`$ and all $`x \in \mathbb{N}`$ if and only if the squarefree first-congruence modulus $`M_{a, d}^{(1)} = \prod_{p^a \le d} p`$ divides $`u`$ (`firstCongModulus_dvd_iff`). The full-jet Mahler modulus $`M_{a, d} = \prod_{p \le d} p^{\max(0,\, \lfloor\log_p d\rfloor + 1 - a)}`$ satisfies $`M_{1, d} = \mathrm{lcm}(1, \ldots, d)`$, while the even-level prime-power modulus $`M_d^{\mathrm{even}} = \prod_{p \le d} p^{\lfloor(\log_p d) / 2\rfloor}`$ satisfies $`M_d^{\mathrm{even}} = \mathrm{lcm}(1, \ldots, \lfloor\sqrt{d}\rfloor)`$ and $`M_{j^2}^{\mathrm{even}} = \mathrm{lcm}(1, \ldots, j)`$.
- **Zero-Prefix Binomial Extremal Theorem & Weighted LCM Product Recovery:** Among nonzero integer functions $`f`$ on $`\{0, \ldots, Y\}`$ ($`n \le Y`$) of interpolation degree at most $`n`$ ($`\Delta^{n+1} f(x) = 0`$ for $`x + n + 1 \le Y`$) that vanish on $`\{0, \ldots, n - 1\}`$ and satisfy $`M \mid \Delta^n f(0)`$ ($`M > 0`$), the supremum norm is at least $`M\binom{Y}{n}`$, with equality if and only if $`f(x) = \pm M\binom{x}{n}`$ across $`\{0, \ldots, Y\}`$ (`zero_prefix_min_sup_norm`, `zero_prefix_eq_min_iff`). In this degree-restricted model the square-degree minima are $`A_j = M_{j^2}^{\mathrm{even}}\binom{t^8}{j^2}`$ (`evenSquareMinNorm` is this closed formula), and on $`Y = t^8`$ they recover $`\prod_{1 \le j < t} \bigl(A_j / \binom{t^8}{j^2}\bigr)^{2j + 1} = \exp(S(t))`$ (`even_square_minima_recover_weighted_lcm`). Dropping the degree bound alone is false: for $`n = M = 1`$ and $`Y \ge 2`$ the function equal to $`1`$ at $`Y`$ and $`0`$ elsewhere has norm $`1 < Y`$. Minimality over all even-level jets needs the jet congruences and the growth hypothesis of the supplement, and its formalization remains open.
- **Constructive Sparse Subsequence Mahler Series & Continuum Family:** For $`a \ge 1`$, any strictly increasing sequence $`X : \mathbb{N} \to \mathbb{N}`$ and nonzero integer weights $`c : \mathbb{N} \to \mathbb{Z}`$, $`f(x) = \sum_{r < x} c_r M_{a, X_r + 1}\binom{x}{X_r + 1}`$ vanishes at $`0`$, coincides on $`\{0, \ldots, X_r\}`$ with its stage-$`r`$ finite truncation, satisfies $`p \mid (f(x + p^a) - f(x))`$ for every prime $`p`$ and every $`x \in \mathbb{N}`$, and has $`\Delta^{X_r + 1} f(0) = c_r M_{a, X_r + 1} \ne 0`$, so $`f`$ agrees on $`\mathbb{N}`$ with no polynomial in $`\mathbb{Q}[X]`$ (`sparseJet_not_polynomial`). Varying binary signs $`\varepsilon : \mathbb{N} \to \mathrm{Bool}`$ ($`c_r = \pm 1`$) embeds injectively into distinct non-polynomial global jets (`signedSparseJet_injective`).
- **Lean 4 Kernel Declarations:** `firstCongModulus`, `mahlerMod1`, `evenJetModulus`, `firstCongModulus_dvd_iff`, `prime_dvd_mahlerMod1_mul_choose_sub`, `mahlerMod1_one_eq_lcmUpTo`, `evenJetModulus_eq_lcmUpTo_sqrt`, `evenJetModulus_sq_eq_lcmUpTo`, `gridSupNorm`, `zero_prefix_newton_multiple`, `zero_prefix_min_sup_norm`, `zero_prefix_eq_min_iff`, `evenSquareMinNorm`, `even_square_minima_recover_weighted_lcm`, `sparseJet`, `sparseJet_eq_stage_of_le`, `sparseJet_sup_norm_le`, `sparseJet_mod_prime_period`, `sparseJet_fwdDiff_at_gap`, `sparseJet_not_polynomial`, `signedSparseJet`, `signedSparseJet_injective`, `signedSparseJet_family_properties`
- **Executable CI Verification:** [`scripts/verify_sampled_and_sumproduct.py`](../scripts/verify_sampled_and_sumproduct.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Explicit Erdős–Szemerédi `h`-Fold Reduction & Dedekind Grassmann Representation Bounds

In [ErdosSzemerediAndDedekind.lean](../ArithmeticJets/ErdosSzemerediAndDedekind.lean), unconditional reductions and representation-theoretic positivity bounds are proved for the archived `ErdosSzemeredi.lean` and `DedekindConjecture.lean` statements:

- **Exact `ThreeSets → ManyTerms` Lattice-Walk Reduction (`ErdosSzemeredi`):** Retaining the exact definitions and `tower 9` constants of `statements_only/ErdosSzemeredi.lean`, `manyTerms_of_threeSets` proves unconditionally that the 3-set sum-product estimate `ThreeSets` implies the $`h`$-fold estimate `ManyTerms` ($`h \ge 2`$) with exact constant $`\mathrm{tower}_9(10^9 h^4 (n + 1)^2 + d + 1)`$, yielding `statement_iff_threeSets`. Removing $`0`$ (`A' = A.erase 0`) ensures $`0 \notin \mathrm{prods}_j(A')`$ in any field $`F`$; for $`(\#A')^{h-1} \ge N_0(d, n')`$ at $`n' = (h - 1)^2(n + 1)`$ and $`N = (\#A')^{h-1}`$, a descending $`(k, j)`$ lattice pigeonhole walk from $`(1, 1)`$ reaches $`k = h`$ or $`j = h`$ in at most $`2(h - 1)`$ steps with exponent $`h - \frac{(h - 1)^2}{n' + 1} \ge h - \frac{1}{n + 1}`$, while smaller sets are absorbed by $`(\mathrm{tower}_9 X)^h \le \mathrm{tower}_9(X + 1)`$. The core 3-set statement `ThreeSets` itself remains open.
- **Dedekind Quotient Residue Formula & Grassmann Fixed-Subspace Positivity (`DedekindConjecture`):** Retaining the exact definitions `Quotient`, `Compositum`, and `Statement` of `statements_only/DedekindConjecture.lean`, `quotient_tower_trans` and `compositum_of_le_left` / `compositum_of_le_right` establish tower transitivity and comparable-subfield composita, while `entire_quotient_eval_one` applies the Dirichlet class number formula at $`s = 1`$ to prove that any entire factor $`g(s)\zeta_k(s) = \zeta_K(s)`$ satisfies $`g(1) = \mathrm{Res}_{s=1}\zeta_K / \mathrm{Res}_{s=1}\zeta_k \ne 0`$. For any finite-dimensional $`k`$-linear representation $`V`$ of a group $`G`$ and arbitrary subgroups $`H_1, H_2 \le G`$ with subgroup join $`J = \langle H_1, H_2 \rangle`$, `fixedSubmodule_sup_eq_inf` ($`V^J = V^{H_1} \cap V^{H_2}`$) and `sup_fixedSubmodule_le_inf` ($`V^{H_1} + V^{H_2} \subseteq V^{H_1 \cap H_2}`$) combine with Grassmann's dimension formula to prove $`\dim_k V^{H_1} + \dim_k V^{H_2} \le \dim_k V^{H_1 \cap H_2} + \dim_k V^J`$ (`grassmann_fixed_finrank_le`, `rep_grassmann_fixed_finrank_le`) with exact surplus $`\dim_k V^{H_1 \cap H_2} - \dim_k(V^{H_1} + V^{H_2}) \ge 0`$, explaining via Frobenius reciprocity why $`\zeta_{KM}(s)\zeta_{K \cap M}(s) / (\zeta_K(s)\zeta_M(s))`$ has non-negative Artin multiplicities even for non-disjoint subfields. Entirety of non-abelian Artin L-functions (`Quotient` and `Compositum` in general) remains open.
- **Lean 4 Kernel Declarations:** `tower_nine_pow_le_succ`, `add_sums_subset_sums_succ`, `mul_prods_subset_prods_succ`, `zero_notMem_prods`, `manyTerms_of_threeSets`, `statement_iff_threeSets`, `EntireFactor`, `quotient_tower_trans`, `compositum_of_le_left`, `compositum_of_le_right`, `entire_quotient_eval_one`, `fixedSubmodule`, `fixedSubmodule_sup_eq_inf`, `sup_fixedSubmodule_le_inf`, `grassmann_fixed_finrank_le`, `grassmann_fixed_finrank_deficit_eq`, `repFixedSubmodule`, `rep_grassmann_fixed_finrank_le`
- **Executable CI Verification:** [`scripts/verify_sampled_and_sumproduct.py`](../scripts/verify_sampled_and_sumproduct.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Cyclicity of tame inertia

Let $E/\mathbb Q$ be a finite Galois extension and let $P$ be a prime above $p$. If $p$ does not divide the ramification index at $P$, then its inertia group is cyclic.

[TameInertia.lean](../ArithmeticJets/TameInertia.lean) chooses $x \in P$ outside $P^2$. The action on $P/P^2$ gives a character into the multiplicative group of the residue field in `exists_inertia_character`. For its kernel $H$, the sum of the translates of $x$ is congruent to $|H|x$ modulo $P^2$. Tameness makes this an invariant element of valuation one, as shown by `exists_fixed_uniformizer`.

Such an element descends to the fixed field of $H$. Its valuation is a multiple of the relative ramification index, which equals $|H|$ because $H$ lies in inertia. Thus `card_eq_one_of_fixed_uniformizer` forces the kernel to be trivial. The theorem `isCyclic_inertia_of_not_dvd` follows from cyclicity of finite multiplicative subgroups of a field. The [verification suite](../scripts/verify_achievements.py) compares tame and wild character kernels in prime-power cyclotomic fields.

---

## Zero-Loss `SzpiroConjectureSharp.OverField` and `SerreUniformityQuestion` Reductions

In [SzpiroAndSerreReductions.lean](../ArithmeticJets/SzpiroAndSerreReductions.lean), exact zero-loss logical reductions are proved on the field-level Szpiro specification (`SzpiroConjectureSharp.OverField`) and the 4-way Serre Galois-image specification (`SerreUniformityQuestion.Statement`), while leaving the open Diophantine and Galois-image estimates themselves open:

- **3-to-1 Zero-Loss Reduction of `SzpiroConjectureSharp.OverField`:** Over any number field $F$, `logMinDisc_le_naiveCurveHeight` proves `logMinDisc W ≤ naiveCurveHeight W` unconditionally for every Weierstrass curve $W$, and `absoluteLogHeight_jInv_le_naiveCurveHeight` proves `absoluteLogHeight (jInv W) ≤ naiveCurveHeight W` whenever `W.Δ ≠ 0` by `WeierstrassCurve.VariableChange` invariance of $`j(W) = c_4^3 / \Delta`$, denominator clearing to local integral models (`exists_model_not_divAt`), finite support of `minDiscOrd` outside bad places (`finite_support_minDiscOrd`), local valuation bounds at minimal models (`posLog_adicAbv_jInv_le_minDiscOrd`), and fiberwise grouping of $`F \to \mathbb{C}`$ into `InfinitePlace F` (`arch_sum_log_max_eq_sum_infinitePlace`). Consequently, `szpiro_three_iff_generalised` and `overField_iff_generalised` reduce the 3-way conjunction `SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C` to `GeneralisedSzpiroFieldSharpWith C` alone with zero constant loss for every `C : ℕ → ℕ → ℕ`.
- **4-to-3 Reduction of `SerreUniformityQuestion.Statement` & Rational Specializations:** For all degrees $d \ge 1$, `serre_threshold_lt_strong_threshold` proves $`2^{2^{2^{20}}} d^4 < 2^{2^{2^{360 d^2 + 13}}}`$; splitting on whether $p \mid \mathrm{discr}(F)$ (`SL_2` vs `GL_2`), `largeImageAbove_imp_strongUniformity` deduces `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`, so `serre_statement_iff` reduces `SerreUniformityQuestion.Statement` from four conjuncts to three (`LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧ SerreUniformity ∧ SerreUniformityRatAbove (2 ^ 2 ^ 161)`). Specializing to $F = \mathbb{Q}$ ($d = 1$, $\mathrm{discr}(\mathbb{Q}) = 1$) yields `largeImageAbove_imp_serreUniformityRatAbove`, `strongUniformity_imp_serreUniformityRatAbove`, `serreUniformity_imp_serreUniformityRatAbove`, and the strict four-threshold hierarchy `serre_rat_threshold_hierarchy` ($`2^{2^{161}} < 2^{2^{505008}} \cdot 2^{120} < 2^{2^{2^{20}}} < 2^{2^{2^{373}}}`$).
- **Lean 4 Kernel Declarations:** `logMinDisc_le_naiveCurveHeight`, `jInv_variableChange`, `arch_sum_log_max_eq_sum_infinitePlace`, `integralAt_c₄_and_Δ`, `exists_model_not_divAt`, `posLog_adicAbv_jInv_le_minDiscOrd`, `finite_support_minDiscOrd`, `absoluteLogHeight_jInv_le_naiveCurveHeight`, `generalisedSzpiro_imp_szpiro`, `generalisedSzpiro_imp_jInvariantHeight`, `szpiro_three_iff_generalised`, `overField_iff_generalised`, `full_imp_containsSpecialLinear`, `serre_threshold_lt_strong_threshold`, `largeImageAbove_imp_strongUniformity`, `serre_statement_iff`, `largeImageAbove_imp_serreUniformityRatAbove`, `strongUniformity_imp_serreUniformityRatAbove`, `serreUniformity_imp_serreUniformityRatAbove`, `serre_rat_threshold_hierarchy`
- **Executable CI Verification:** [`scripts/verify_szpiro_and_serre.py`](../scripts/verify_szpiro_and_serre.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Cube classes split by an elementary abelian extension

Let $L/K$ be a finite Galois extension with abelian group of exponent dividing three. Assume $K$ contains a primitive cube root of unity. Exactly $[L:K]$ classes in $K^\times/(K^\times)^3$ become cubes in $L$, including the trivial class. This is `split_classes_card` in [CubicKummer.lean](../ArithmeticJets/CubicKummer.lean).

A root $x$ with $x^3\in K^\times$ gives the character $\sigma\mapsto\sigma(x)/x$. Conversely, Hilbert 90 supplies such an eigenvector for every character, and its cube descends to $K$. Two eigenvectors give the same character precisely when their cubes represent the same class. The bijection `split_classes_equiv` and finite abelian duality give the count. Bounding which classes can occur subject to a ramification restriction is a separate arithmetic problem.

The [verification script](../scripts/verify_achievements.py) enumerates all elements of cubic extensions of the fields of orders 7, 13 and 19. It computes the Frobenius action directly and checks that all three split classes correspond to distinct characters.

---

## Class-group torsion in a fixed extension

For $\ell\ge 1$, call an ideal class realized in $L/K$ if some representative $I$ satisfies $I^\ell=(x)$ with $x=a^\ell$ for $a\in L$. Every $\ell$-torsion class is realized in an extension of degree at most $\ell$, by adjoining a root of $T^\ell-x$.

[The fiber bound](../ArithmeticJets/KummerFibers.lean) gives at most $\ell^{[L:K]}$ realized classes in a fixed finite extension. For each embedding $\varphi$ over $K$, the ratio $\varphi(a)/a$ is an $\ell$-th root of unity. If two ratio lists coincide, the quotient of the chosen roots descends to $K$ by separability. Clearing denominators and cancelling equal ideal powers identifies the two classes. This works even when $L/K$ is not normal.

A covering family of $N$ such fields therefore gives at most $N\ell^\ell$ torsion classes. The [counting argument](../ArithmeticJets/KummerCounting.lean) below uses the ramification of these fields to construct such a cover. The [verification suite](../scripts/verify_achievements.py) checks the ratio argument over the quadratic extension of the field with three elements.

- **Lean 4 Kernel Declarations:** `descend_of_embeddings`, `card_le_of_radicals`, `mk0_eq_of_kummer`, `exists_adjoin_radical`, `pow_eq_one_of_realized`, `card_realizedClasses_le`, `exists_realizing_extension`, `torsion_le_of_cover`

---


## Uniform complex conjugation

An element $x$ of $\overline{\mathbb{Q}}$ is called CM here if one element $y$ realizes complex conjugation of $x$ under every complex embedding at once. [CMConjugation.lean](../ArithmeticJets/CMConjugation.lean) takes $y = \zeta^{-1}$ for a root of unity $\zeta$, and transports the identity or the canonical CM involution for elements of totally real or CM number subfields. Together these give the `CMFieldProperties` conjunct of the torsion statement.

- **Lean 4 Kernel Declarations:** `isCM_of_isOfFinOrder`, `isCM_map`, `cmFieldProperties`

---

## 3. Critical-Scale Finite Polynomial Rigidity, the Hasse–Schmidt Dead-Zone Barrier, & $2\times 2$ Matrix Recurrences

- **Context & Problem Solved:** Open Question 1 of `Jet-extensions.tex` (§8.3) asked how sharply finite polynomial rigidity on $\{0, \ldots, N\}$ approaches or crosses the scalar single-recurrence constant $`\lambda_- = \frac{a}{a+1} 2^{-1/a}`$ ($\frac{\sqrt{2}}{3} \approx 0.471405$ at $a = 2$). We prove three complementary results: (a) scalar differentiated recurrences reach all the way to the exact smoothed Chebyshev functional $`\mathcal{S}_a(\lfloor N/2\rfloor) - 4\log N`$ with uniform degree $`O_a(N^{1/a}/\log N)`$; (b) no pure propagation of $M = o(N)$ Hasse–Schmidt divided derivatives of a single polynomial of degree $r > N/2$ can eliminate middle-interval kernels because of an explicit trinomial dead-zone obstruction; and (c) $2\times 2$ split-block matrix recurrences cross $`\lambda_-`$ strictly to $`\lambda_{\mathrm{mat}}(2) \approx 0.48321380 > \frac{\sqrt{2}}{3}`$.
- **Mathematical Statement:**
  1. **Critical-Scale Scalar Threshold:** With $d = \lfloor N/2\rfloor$ and $`\mathcal{S}_a(d) = \frac{a}{d+1}\int_1^{d^{1/a}} t^{a-1}\vartheta(t)\,dt`$, Stieltjes integration by parts gives $`\sum_{p \le d^{1/a}} p^a \log p = d\,\vartheta(d^{1/a}) - (d+1)\mathcal{S}_a(d)`$, cancelling $d\,\vartheta(d^{1/a})$ identically and forcing polynomiality of every jet on $\{0, \ldots, N\}$ with $`\log\lVert f\rVert_\infty \le \mathcal{S}_a(\lfloor N/2\rfloor) - 4\log N`$.
  2. **$`X`$-Stripped Hasse–Schmidt Trinomial Dead-Zone Barrier ($\deg P > N/2$):** For $1 \le M < r \le N$ with $N + 2M + 2 \le 2r$ ($r = \lfloor\theta N\rfloor, \theta > \frac{1}{2}$), the trinomial $P(X) = 1 + X^M + X^r$ has origin-stripped Hasse–Schmidt operators $`\widetilde{P}_0(E)f(x) = f(x) + f(x+M) + f(x+r)`$ and $`\widetilde{P}_j(E)f(x) = \binom{M}{j}f(x) + \binom{r}{j}f(x+r-M)`$ ($1 \le j < M$). Every $f : \mathbb{N} \to \mathbb{Z}$ supported inside the non-empty dead-zone interval $[N - r + M + 1, r - M - 1]$ (dimension $2r - N - 2M - 1$) satisfies $`\widetilde{P}_0(E)f(x) = 0`$ for all $x \le N - r$ and $`\widetilde{P}_j(E)f(x) = 0`$ for all $1 \le j < M$ and all $x \le N - (r - M)$.
  3. **$`2\times 2`$ Matrix Recurrence Crossing $`\lambda_-`$:** Coupling central-gap blocks $`A_0(X) + X^g B_0(X)`$ via $X\frac{d}{dX}$ raises the finite-rigidity threshold to $`\lambda_{\mathrm{mat}}(a) = \sup_{2/3 < s < 1} V_a(s)/(1+s)^{1/a}`$, reaching $0.48321380 > \frac{\sqrt{2}}{3}$ at $a = 2, s \approx 0.772352$.
- **Proof Idea:** For every valid shift $0 \le x \le N - r$, $x \le N - r < N - r + M + 1$, $x + M \le N - r + M < N - r + M + 1$, and $x + r \ge r > r - M - 1$, so all three terms of $`\widetilde{P}_0(E)f(x)`$ miss $[N - r + M + 1, r - M - 1]$. Similarly, for every $0 \le x \le N - (r - M)$, $x \le N - r + M < N - r + M + 1$ and $x + r - M \ge r - M > r - M - 1$, so both terms of $`\widetilde{P}_j(E)f(x)`$ ($1 \le j < M$) miss the dead-zone interval identically.
- **Lean 4 Kernel Declarations:** `trinomOp0`, `trinomOpPos`, `hasse_schmidt_trinomial_dead_zone`, `hasse_schmidt_dead_zone_nontrivial`, `X_pow_char_pow_sub_one`, `int_poly_natDegree_eq_zero_of_mod_p_period`
- **Executable CI Verification:** `verify_achievement_3_finite_rigidity_and_dead_zone` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §4, Theorem 4.2

---

## 4. Depth-1 vs. Depth-2 Polynomial Interpolation Phase Transition ($\mathbb{Z}$ & `CuspRing` vs. $\mathbb{Z}[X]$)

- **Context & Problem Solved:** Why do congruence-preserving maps $(x - y) \mid (D(x) - D(y))$ admit non-polynomial examples over $1$-dimensional rings such as $\mathbb{Z}$ and the cusp subring $\mathbb{Q}[X^2, X^3]$, yet collapse globally to polynomials over $\mathbb{Z}[X]$ and every Noetherian domain whose localizations at maximal ideals have depth $\ge 2$? We formalize both sides of this commutative-algebraic phase transition in Lean 4.
- **Mathematical Statement:**
  1. **Depth-1 Non-Polynomial $\mathbb{Z}$-Jet:** Define $`D(x) = 12\binom{x}{4} = \frac{x(x-1)(x-2)(x-3)}{2} : \mathbb{Z} \to \mathbb{Z}`$. Because $24$ divides the product of any four consecutive integers and $\mathrm{lcm}(1, 2, 3, 4) = 12$, $D$ satisfies `IsJet (fun z ↦ z) D` (`(x - y) ∣ (D x - D y)` for all $x, y \in \mathbb{Z}$). Yet for every polynomial $P \in \mathbb{Z}[X]$, $24 \mid (P(4) - 4P(3) + 6P(2) - 4P(1) + P(0))$, whereas $\Delta^4 D(0) = D(4) = 12$, so no $P \in \mathbb{Z}[X]$ agrees with $D$ even on $\{0, 1, 2, 3, 4\}$.
  2. **Depth-1 Cusp Counterexample (`CuspRing`):** In $R = \mathbb{Q}[X^2, X^3] \subset \mathbb{Q}[X]$, $(a, b, c) = (X^2, X^3, X^2 + X^3)$ are pairwise `IsRelPrime` and $(u, v) = (X^6, 0)$ satisfies all three pairwise congruences, yet $abc \nmid (cu - av)$ and no $P \in R[T]$ interpolates $(0, 0), (a, u), (c, v)$.
  3. **Depth-2 $\mathbb{Z}[X]$ Collapse:** Adjoining a single indeterminate raises $`\mathrm{depth}(\mathbb{Z}[X]_{\mathfrak{m}})`$ to $2$: for *any* congruence-preserving map $D : \mathbb{Z}[X] \to \mathbb{Z}[X]$ satisfying `IsJet (fun f ↦ f) D` with $D(0) = D(1) = D(2) = D(3) = 0$ and $D(4) = c \in \mathbb{Z}$, evaluating the congruence conditions at the generic point $X \in \mathbb{Z}[X]$ forces $X(X-1)(X-2)(X-3) \mid D(X)$ and $(X - 4) \mid (D(X) - c)$, hence $24 \mid c$, killing $c = 12$.
- **Proof Idea:** Over $\mathbb{Z}[X]$, pairwise coprimality/monic division by $X, X - 1, X - 2, X - 3$ in $\mathbb{Z}[X]$ writes $D(X) = X(X-1)(X-2)(X-3)Q(X)$ for some $Q \in \mathbb{Z}[X]$; substituting $X = 4$ into $(X - 4) \mid (D(X) - c)$ gives $c = D(4) = 24 Q(4)$, so $24 \mid c$.
- **Lean 4 Kernel Declarations:** `jetBinom4`, `twentyFour_dvd_four_consecutive`, `jetBinom4_isJet`, `fourthDiff_poly_dvd_twentyFour`, `jetBinom4_not_int_poly`, `depth2_zx_kills_nonpoly_binom4`, `CuspRing`, `cusp_pairwise_isRelPrime`, `cusp_compatible_not_interpolable`, `three_site_poly_interp_iff`
- **Executable CI Verification:** `verify_achievement_4_depth1_vs_depth2` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §2, Theorem 2.2(b)–(c)

---

## The first nonzero difference heights on the line

The [difference height](../ArithmeticJets/DifferenceHeight.lean) in the Sharp Mordell
line estimate is the projective logarithmic height of all ordered differences.
It is invariant under invertible affine coordinate changes and bounds the
height of each ratio of differences. It vanishes on any tuple taking at most
two values, including the empty tuple. For three entries with $y_1\ne y_0$, put
$z=(y_2-y_0)/(y_1-y_0)$. The exact height is then $h([1:z:1-z])$.

Squaring the coordinates removes signs and doubles the height. Selection of
coordinates can only decrease height, so the two orientations of each edge
and the diagonal zeros contribute nothing extra. This reduces the first
potentially nonzero case to a triple with a linear relation. Bounding that
height by the conductor is still open.

For nonnegative $a,b,B$, the [Sharp Mordell line estimate](../ArithmeticJets/SharpMordell/LineRange.lean)
holds in degrees zero, one and two. The left side vanishes and the prime
and discriminant terms are nonnegative. For a cubic it suffices to check
distinct roots and the single projective triple above. The inequality still
uses $h_E([1:z:1-z])/[E:F]$ over the original fields and the same set of
primes. At diagonal index $s$, this leaves the cubic case when $s\ge 3$
and the original estimates for $4\le n\le s$. Both coefficients remain
$1+1/(s+1)$ and the additive constant remains $\mathrm{ack}(16,s+5)$.

- **Lean 4 Kernel Declarations:** `line_bound_nonneg`, `line_height_small`, `cubic_injective`, `line_height_three_iff`, `line_range_iff`, `diagonal_line_iff`
- The [rational replay](../scripts/verify_line_small.py) checks all 259 ordered lists of length at most three on a six-element grid, including repeated entries.

There is a [sharp comparison](../ArithmeticJets/DifferenceHeight/Centered.lean)
for every finite tuple over a number field $K$. Fix any entry $y_o$. Replacing
all pairwise differences by the single tuple $(y_i-y_o)_i$ decreases the
logarithmic height by at most $[K:\mathbb{Q}]\log 2$. At each finite place the
two maxima agree by the ultrametric inequality. At each infinite place the
triangle inequality gives a factor of at most two. The triple $(0,1,-1)$
with base point zero attains the upper bound over the rationals.

- **Lean 4 Kernel Declarations:** `DifferenceHeight.affine`, `restrict_le`, `ratio_le`, `signed_le`, `two_values`, `small`, `three`, `three_normalized`, `centered_bounds`, `normalized_bounds`, `sharp_example`
- The rational checks clear denominators and divide by the common gcd before comparing heights.

### Changing the field of definition

For a tower of number fields $F\subseteq K\subseteq L$ and any finite tuple
$x$ over $K$, the [projective height formula](../ArithmeticJets/DifferenceHeight/BaseChange.lean)
gives $h_L(x)=[L:K]h_K(x)$. Applying this to all ordered differences yields

$$
\frac{H_L(y)}{[L:F]}=\frac{H_K(y)}{[K:F]}.
$$

Thus extending the field to split a polynomial preserves the normalized
difference height of a tuple already defined over $K$. Clear one common
denominator. The ideal generated by the integral coordinates has absolute
norm raised to the power $[L:K]$ after extension. At infinity each complex
embedding has exactly $[L:K]$ extensions. The zero tuple has multiplicative
height one, which also handles empty and constant configurations.

- **Lean 4 Kernel Declarations:** `DifferenceHeight.mulHeight_map`, `logHeight_map`, `normalized_logHeight_map`, `normalized_height_map`
- The [exact Gaussian integer checks](../scripts/verify_height_field.py) compare rational triples and their differences over $\mathbb{Q}$ and $\mathbb{Q}(i)$ under four projective scalings.

### Comparing different factorizations

Suppose a polynomial over $F$ factors into monic linear factors over two
number fields $K$ and $L$, with root tuples $x$ and $y$. Their
[normalized difference heights](../ArithmeticJets/DifferenceHeight/RootHeight.lean)
satisfy $H_K(x)/[K:F]=H_L(y)/[L:F]$. Neither field needs to contain the other.

Embed both fields over $F$ in an algebraic closure and take the compositum of
their images. Evaluating the two products there shows that the root tuples
have the same range. Each tuple can therefore be selected from the other,
so the two height inequalities give equality. This also covers repeated roots
and the empty product. The conductor bound for this common height remains open.

- **Lean 4 Kernel Declarations:** `DifferenceHeight.height_eq_of_prod_eq`, `map_factorization`, `common_number_field`, `normalized_height_embedding`, `normalized_height_eq_of_factorizations`
- The [exact factorization checks](../scripts/verify_root_height.py) expand six products in every distinct ordering, including a conjugate pair over $\mathbb{Q}(i)$.

### Bounding the degree needed to test root heights

For a separable polynomial with a full factorization of length $n$, testing
a normalized difference-height bound over all number fields above $F$ is
[equivalent](../ArithmeticJets/DifferenceHeight/RootDegree.lean) to testing it
over extensions whose degree divides $n!$. The right-hand side is unchanged.

Indeed, the Galois group of the splitting field acts faithfully on the $n$
roots, so its order divides $n!$. Enumerating the roots there gives a second
factorization of the same length and the same normalized height. For example,
$X^2-2$ splits over $\mathbb{Q}(\sqrt{2},\sqrt{3})$ of degree four, but
$\mathbb{Q}(\sqrt{2})$ of degree two suffices. This reduction leaves the
numerical height estimate open.

- **Lean 4 Kernel Declarations:** `DifferenceHeight.splitting_degree_dvd_factorial`, `exists_root_list`, `exists_factorization_of_degree_dvd`, `root_height_bound_iff_degree_dvd`
- The [permutation checks](../scripts/verify_root_degree.py) compute images, kernels and cosets for the two sign changes and the full symmetric group on three letters.

### Comparing a tuple with its triples

Write $H$ for the logarithmic height of all ordered differences. Choose two
indices $o,j$ with $y_o\ne y_j$. The [anchored sum](../ArithmeticJets/DifferenceHeight/Anchored.lean)
satisfies

$$
H(y) \le \sum_{i\ne o,j} H(y_o,y_j,y_i) + [K:\mathbb{Q}]\log 2.
$$

After sending the anchors to zero and one, the normalized coordinates occur in
the Segre product of the individual projective pairs. Its height is the sum of
their heights. Passing to all differences costs the archimedean error only once.

Even the largest height among **all** triples can fall arbitrarily far short.
For integers $p\ge 2$, the [quadruple](../ArithmeticJets/DifferenceHeight/Quadruple.lean)
$(0,p,2p-1,p(2p-1))$ has height $\log(p(2p-1))$ because the differences are
primitive. Deleting any one entry and dividing the remaining differences by
$p-1$, $2p-1$, $p$ or $1$, respectively, gives integers of absolute value at
most $2p$. Thus every triple has height at most $\log(2p)$, even with repeated
indices. The [unbounded gap](../ArithmeticJets/DifferenceHeight/Gap.lean)
rules out a maximum plus a fixed constant. The sharp conductor bound remains open.

- **Lean 4 Kernel Declarations:** `anchored_sum_erase`, `quad_height`, `quad_omit_le`, `quad_triple_le`, `unbounded_triple_gap`
- The rational tests check all distinct anchor values on a finite grid and all 64 ordered triples for each of 100 quadruples.

---

## Global Wronskian attainment and a three-site abc criterion

For coprime integers with $a + b = c$, [GlobalWronskian.lean](../ArithmeticJets/GlobalWronskian.lean) constructs a jet on all of $\mathbb{Z}$ whose Wronskian $cD(a) - aD(c)$ equals the signed core `divRadical (a*b*c)`. The negative square realizes the full product $abc$. At each prime a reflected Buium jet removes one factor, and Bézout combinations remove one copy of every distinct prime at once.

[RationalAbc.lean](../ArithmeticJets/RationalAbc.lean) uses this to compute the least error with which a non-collinear global jet fits an affine function at the sites $0, a, c$. For positive coprime $a, b$ it is exactly $\mathrm{divRadical}(abc)/(2c)$. Consequently the natural-number abc inequality with any exponent increment and constant is equivalent to a uniform three-site fit bound with the same two parameters.

- **Lean 4 Kernel Declarations:** `wronskian_reflection`, `integer_wronskian_product`, `integer_global_attainment`, `fits_iff`, `naturalInequalityAt_iff`

---

## Prime factors after cancelling the common gap

For a primitive integer collision at prime exponent $q\ge 5$, write $a-c=3x$ and $d-b=y$ with $xy\ne 0$. Suppose $3|x|<2^q$ and $3|y|<2^q$. Put $g=\gcd(|x|,|y|)$. Every prime factor of either $|x|/g$ or $|y|/g$ is congruent to one modulo $2q$. Consequently **both reduced gaps are one modulo $2q$**, even when neither gap is below the linear cutoff.

The [proof](../ArithmeticJets/FueterGapFactors.lean) compares multiplicities at every prime $p$ for which $q$ does not divide $p-1$. Raising to the power $q$ permutes the residue field. If one pair has both coordinates divisible by $p$, the opposite weighted gap must absorb $p^q$ for $p\ne q$, or at least $q^{q-1}$ for $p=q$. Both exceed the allowed gaps. On the remaining pairs the linear and powered differences have equal valuations except at $q$, where lifting adds exactly one on both sides when the gaps are divisible by $q$. Cancelling the coefficient three gives matching valuations of $x$ and $y$. Only primes with $q\mid p-1$ can remain, and these are odd.

- **Lean 4 Kernel Declarations:** `small_prime_coprime`, `coprime_prime_gap`, `coprime_gap_lift`, `prime_exp_gap_emultiplicity`, `prime_exp_gap_lift`, `exponential_gap_unit`, `exponential_gap_valuation`, `modEq_one_of_prime_factors`, `reduced_gap_prime`, `reduced_collision_gaps`
- The function `verify_small_prime_gaps` checks repeated exponent factors, residue fields beyond the linear cutoff, and cancellation on normalized gaps up to 350. At $q=7$ it retains the distinct reduced values 1 and 29. These local conditions alone do not prove a collision exists.

---

## Small gaps at prime exponents

Let $q\ge 5$ be prime and suppose $a^q+3b^q=c^q+3d^q$ over the integers. The [small-gap theorem](../ArithmeticJets/FueterGaps.lean) shows that if $|a-c|<3(2q+1)$ and $|d-b|<2q+1$, then $a-c=3(d-b)$.

Thus any collision off the linear relation $a+3b=c+3d$ has largest absolute coordinate $H>q$. This improves the earlier $H>q/2$ bound in this case. It does not exclude collisions on the linear relation or at large height.

Write $x=(a-c)/3$ and $y=d-b$. For each prime $p<2q+1$, raising to $q$ is injective modulo $p$ because $q$ is coprime to $p-1$. In particular $x$ is integral. First remove common prime factors of all four coordinates. At $p\ne q$, powering preserves the valuation of a difference unless both endpoints are multiples of $p$. Such a pair forces the opposite weighted gap to be divisible by $p^q>6q$, impossible for a nonzero gap in range. At $p=q$, the nonzero normalized gaps have absolute value below $q^2$, so divisibility alone determines their valuations. All prime factors of $|x|$ and $|y|$ lie below the cutoff. Unique factorization gives $|x|=|y|$ and monotonicity fixes the sign.

- **Lean 4 Kernel Declarations:** `small_prime_gap`, `gap_eq_of_small_factors`, `small_power_bound`, `small_gap_lift`, `small_gap_unit`, `gap_at_exponent`, `normalized_gap_valuation`, `primitive_small_gaps`, `proportional_small_gaps`, `nonproportional_size`
- The function `verify_small_prime_gaps` checks the residue permutations, lifting on signed pairs, the strict cutoff and reconstruction of the normalized gaps.

---

## Recovering residues at the exponent prime

Let $q\ge 5$ be prime and put $F(a,b)=a^q+3b^q$ for integers $a,b$.
Fermat reduction gives $q\mid F(a,b)$ exactly on the line $q\mid a+3b$.
On that line the [lift modulo the square](../ArithmeticJets/FueterWieferich.lean) is

$$
q^2\mid F(a,b)+3(3^{q-1}-1)b^q.
$$

Indeed, the difference of two $q$-th powers of congruent integers gains a second
factor of $q$ from the geometric sum. Apply this to $a$ and $-3b$.
For a base-three Wieferich prime, meaning $q^2\mid 3^{q-1}-1$, the whole line lifts
to zero. For instance, $121\mid F(-3,1)$ at $q=11$.

Otherwise, when $q\mid F(a,b)$, agreement with $F(c,d)$ modulo $q^2$ is equivalent
to agreement of both coordinates modulo $q$. In particular, divisibility by $q^2$
forces both inputs to be multiples of $q$. Removing that common factor divides the
value by $q^q$, so for every $k\ge 0$ we have

$$
q^{qk+2}\mid F(a,b)\quad\text{if and only if}\quad
q^{k+1}\mid a\ \text{ and }\ q^{k+1}\mid b.
$$

Thus any nonzero value has valuation congruent to zero or one modulo $q$, and equal
values have identical common powers of $q$ in their two representations. This local
condition leaves rational injectivity open.

- **Lean 4 Kernel Declarations:** `pow_shift_sq`, `prime_pow_reduction`, `wieferich_cancel`, `value_dvd_iff_line`, `value_next_digit`, `value_square_iff`, `value_residues_iff`, `value_power_descent`, `value_power_iff`, `collision_common_powers`, `value_power_jump`, `eleven_zero_lift`
- The function `verify_fueter_wieferich` checks every lift of the line modulo $q^2$ for primes from 5 through 31 and tests signed inputs at four scales.

---

## Which odd endpoints can survive a collision?

Suppose distinct integer pairs satisfy $a^q+3b^q=c^q+3d^q$ at a prime $q\ge 5$, with all coordinates of absolute value at most $q$. The [dyadic reduction](../ArithmeticJets/FueterDyadic.lean) orders the signed pairs $(a,-c)$ and $(d,-b)$ as $(r,u)$ and $(s,v)$ with $r,s$ odd and $u,v$ even. Indeed, the gaps are proportional, and an even gap would force the two consecutive maxima to have the same parity by the local unit test at two. The reordered endpoints satisfy

$$
r+u=3(s+v),\qquad \max(|r|,|u|)=1+\max(|s|,|v|)\le q,\qquad
2^q\mid r^q-3s^q.
$$

The congruence holds because the powers of the even endpoints vanish modulo $2^q$. More generally, for odd $n$ any two odd pairs satisfying this congruence at exponent $n$ have determinant divisible by $2^n$. This follows by lifting the difference of the two $n$-th powers of the cross products. In a box of radius $B$ with $2B^2<2^n$, their determinant must vanish, so their rational ratios agree.

The Python check `verify_dyadic_endpoints` tests every prime from 5 through 1000. Taking $s>0$ by simultaneous negation, only $(q,r,s)=(5,-1,5)$ and $(11,7,5)$ survive the congruence and the bounds $|r|,|s|\le q$. Neither satisfies the remaining conditions for any even $u,v$. Lean proves injectivity in these two exceptional boxes directly. [Lean now proves injectivity](../ArithmeticJets/FueterBoxCertificates.lean) for **every prime from 5 through 1000** on the full signed box of radius $q$. The unbounded rational problem remains open.

For each odd exponent from 13 through 999, the Lean kernel checks a triple $(k,U,V)$ of positive integers. The two odd numbers $U,V$ are coprime and satisfy

$$
k \le q,\qquad U>q,\qquad q(U+V)<2^k,\qquad 2^k \mid U^q-3V^q.
$$

At prime exponents, the odd endpoints above then give $2^k \mid rV-Us$. The strict size bound makes the determinant zero, so $U$ divides the nonzero integer $r$ despite $|r|\le q<U$. For example, $(k,U,V)=(10,31,37)$ works at $q=13$, with determinant bound $884<1024$. At seven the signed ratio $-9/5$ gives a direct contradiction, and the two earlier exceptional boxes cover five and eleven. Only the certificate checks extend to composite exponents in this interval.

- **Lean 4 Kernel Declarations:** `short_odd_ratio_dvd`, `boxCert_sound`, `boxRows_sound`, `short_determinant_impossible`, `separates_box_of_cert`, `separates_box_seven`, `small_box_witness`, `separates_box_thousand`
- The function `verify_box_certificates` regenerates all 494 rows independently and compares them with the Lean data.

- **Lean 4 Kernel Declarations:** `odd_gap_endpoint`, `odd_collision_residue`, `odd_ratio_dvd`, `odd_ratio_eq`, `odd_small_gap`, `signed_endpoint_order`, `small_height_dyadic`, `eleven_endpoint_exclusion`, `separates_box_five`, `separates_box_eleven`

---

## Signed boxes at Fermat and Mersenne primes

Let $q \ge 5$ be prime with either $q-1$ or $q+1$ a power of two. The [signed box theorem](../ArithmeticJets/FueterDyadicPrimes.lean) proves that $x^q+3y^q$ is injective on the integer pairs with $|x|,|y| \le q$. Consequently every collision of distinct rational pairs has multiplicative projective height strictly above $q$ after the four coordinates are taken together. The result places no upper bound on that height, so unrestricted rational injectivity remains open.

For the odd endpoints above, repeated squaring gives $w^{2^m} \equiv 1$ modulo $2^{m+2}$ for every odd $w$ and $m \ge 1$.

- If $q=2^m+1$, the congruence gives $r \equiv 3s$ modulo $4(q-1)$. The second maximum is at most $q-1$, and $s$ is odd, so $|s| \le q-2$. This forces $r=3s$ and hence $u=3v$. The two maxima would be in ratio three and differ by one, which is impossible for integers.
- If $q+1=2^m$, multiply the congruence by $rs$ to obtain $s \equiv 3r$ modulo $4(q+1)$. The box forces $s=3r$. Cancelling the odd factor in the original congruence gives $2^q \mid 3^{q+1}-1$. Repeated squaring from $3^2-1=8$ gives exactly $m+2$ factors of two, fewer than $q$.

- **Lean 4 Kernel Declarations:** `offLines_integer_collision`, `inverse_endpoint_mod`, `direct_endpoint_mod`, `period_modulus`, `odd_two_power_mod`, `odd_two_power_cancel`, `three_pow_two_exact`, `mersenne_power_small`, `fermat_ratio_impossible`, `mersenne_ratio_eq`, `inverse_ratio_no_lift`, `separates_box_dyadic_primes`, `dyadic_prime_height`
- The function `verify_dyadic_prime_boxes` checks both congruences, the sharp power of two, and direct signed box enumeration for the small primes in these families.

---

## Which odd exponents need an injectivity proof?

For $B\ge 2$, injectivity of $x^n+3y^n$ on rational pairs for all odd $n\ge B$ is equivalent to checking the odd primes in range and the odd composites $B\le n<B^2$ whose proper divisors are all below $B$. For example, when $B=10$, the exponent $15$ needs checking but $33$ follows from $11$.

If $n=mk$ is odd, first raise both coordinates to the power $k$, then apply the map at exponent $m$. Both steps preserve injectivity if the map at $m$ is injective. Consequently a least failing exponent has no proper divisor in range. If composite, it is the product of two proper divisors, giving the strict upper bound. [The proof](../ArithmeticJets/FueterExponents.lean) treats the sixfold tower threshold and the strict rational threshold without any height hypothesis. Proving injectivity at the remaining exponents is open. The function `verify_minimal_exponents` checks the divisor reduction on small intervals.

- **Lean 4 Kernel Declarations:** `separates_of_dvd`, `minimal_exponents`, `strict_threshold`, `tower_threshold`

---

## Two-flag logarithmic jet Smith normal forms, greedy contact bounds, and extremal curves

In [LogarithmicJetSmithDefects.lean](../ArithmeticJets/LogarithmicJetSmithDefects.lean), Section 6 of `Jet-extensions` (Theorems 6.2, 6.3, and 6.4) is formalized in three parts:

- **Two-flag simultaneous basis & polynomial logarithmic jet Smith reduction:** For any field $k$, finite-dimensional vector space $V$ over $k$, and pair of decreasing subspace filtrations $`F, H' : \mathbb{N} \to \mathrm{Submodule}\;k\;V`$ (`Antitone F`, `Antitone H'`), the intersection dimension `interDim k F H' a m` $`= \dim_k(F_a \cap H'_m)`$ and two-flag multiplicity `flagMult k F H' a m` $`= d_{a,m} + d_{a+1,m+1} - (d_{a+1,m} + d_{a,m+1})`$ (integer lift `flagMultInt`) satisfy Grassmann supermodularity `interDim_supermodular` and `flagMult_eq_finrank_sub_sup` ($`\nu_{a,m} = \dim_k(F_a \cap H'_m) - \dim_k((F_{a+1} \cap H'_m) + (F_a \cap H'_{m+1})) \ge 0`$, `flagMult_coe_int`, `flagMultInt_nonneg`), vanish below the diagonal whenever $`\forall r,\; H'_r \le F_r`$ (`flagMult_eq_zero_of_lt`), and satisfy row, column, 2D tail, total, and exact defect telescoping sums under $`F_0 = H'_0 = V`$, $`F_L = H'_L = \{0\}`$, and $`\forall r,\; H'_r \le F_r`$ (`sum_range_row_flagMult`, `sum_range_col_flagMult`, `sum_Ico_sum_Ico_flagMult_eq_interDim`, `sum_range_sum_range_flagMult_eq_finrank`, `two_flag_defect_sum_eq`: $`\sum_{a < L}\sum_{m < L}(a - m)\nu_{a,m} = \sum_{1 \le r < L}(\dim_k F_r - \dim_k H'_r)`$). Under the same bounded nested two-flag hypotheses ($`F_0 = H'_0 = V`$, $`F_L = H'_L = \{0\}`$, and $`\forall r,\; H'_r \le F_r`$), `exists_twoFlag_simultaneous_basis` constructs a `TwoFlagSimultaneousBasis` $`(v_i, a_i, m_i)`$ with $`v_i \in (F_{a_i} \setminus F_{a_i+1}) \cap (H'_{m_i} \setminus H'_{m_i+1})`$, $`m_i \le a_i`$, cell counts $`\#\{i \mid a_i = a \land m_i = m\} = \nu_{a,m}`$, span $`\mathrm{span}_k\{v_i \mid a \le a_i \land m \le m_i\} = F_a \cap H'_m`$ for all $(a, m)$, and $`\sum_i (a_i - m_i) = \sum_{1 \le r < L}(\dim_k F_r - \dim_k H'_r)`$ (`TwoFlagSimultaneousBasis.sum_exponents_eq_defect`). On $R[X]$ over any commutative ring $R$, the logarithmic derivation `logDerivPoly` ($p \mapsto X p'$) satisfies `logDerivPoly_mul`, `logDerivPoly_X_pow`, `logDerivPoly_iterate_X_pow`, and `logDerivPoly_iterate_divByMonic_eval_zero`; for polynomials $`f_i \in R[X]`$ with $`X^{a_i} \mid f_i`$ and $`m_i \le a_i`$, the monic-quotient matrices `logJetMatrix` and `reducedLogJetMatrix` satisfy $`J_b = R_b \cdot \mathrm{diag}(X^{a_i - m_i})`$ (`logJetMatrix_entry_eq_reduced_mul_X_pow`, `logJetMatrix_eq_reduced_mul_diagonal`, `logJetMatrix_det_eq_reduced_mul_X_pow`) and $`\det(R_b(0)) = (\prod_i \mathrm{coeff}_{a_i}(f_i))\det(\mathrm{Vandermonde}(a))`$ (`reducedLogJetMatrix_eval_zero_eq`, `reducedLogJetMatrix_eval_zero_det`), which is nonzero over any integral domain when $`\mathrm{coeff}_{a_i}(f_i) \ne 0`$ and $(a_i : R)$ are pairwise distinct (`reducedLogJetMatrix_eval_zero_det_ne_zero`, `reducedLogJetMatrix_eval_zero_det_ne_zero_charZero`).
- **Abstract curve Wronskian defect ledger, base-change ramification law, & greedy polynomial attainment:** `CurveWronskianLedger` models the local-to-global curve divisor ledger on a finite active point set `Pts` $\supseteq S$ with hypothesized global Wronskian degree $`(n + 1)h + \binom{n+1}{2}(2g - 2)`$ and boundary contact sum $qh$ (no algebraic-geometric curve scheme, line-bundle cohomology, or differential sheaf is formalized in Lean), proving `logJetOrderCapacity_eq_mul`, `sum_orders_eq_choose_add_offBoundaryDefect`, `offBoundaryDefect_eq_zero_iff`, `onBoundaryDefect_eq_zero_iff`, `onBoundaryDefect_submodules_eq_zero_iff`, the global identity $`((q - n - 1)h : \mathbb{Z}) + \deg\Delta_\gamma = \binom{n+1}{2}(2g - 2 + |S|)`$ (`CurveWronskianLedger.capacity_add_globalDefect_int`, `CurveWronskianLedger.capacity_add_globalDefect_nat`, `CurveWronskianLedger.capacity_le_bound_int`), the zero-defect characterization (`CurveWronskianLedger.globalDefect_eq_zero_iff`), and the finite-cover ramification scaling laws adding $`\binom{n+1}{2}(e_{b'} - 1)`$ off $S$ while multiplying by $`e_{b'}`$ on $S$ (`offBoundaryDefect_scale_eq`, `onBoundaryDefect_stretched_eq`, `pullbackPointDefect_eq`, `pullbackGlobalDefect_eq`, `pullbackGlobalDefect_eq_zero_of_unbranched_off_S`). For any sorted contact weight tuple `m : Fin (n + 1) → ℕ` (`Monotone m`), the recursive sequence `greedyOrder m` ($`b_0 = m_0`$, $`b_{i+1} = \max(m_{i+1}, b_i + 1)`$; `greedyOrder_zero`, `greedyOrder_succ`, `le_greedyOrder`, `strictMono_greedyOrder`, `greedyOrder_le_of_strictMono`, `monotone_le_of_tail_card_le`) satisfies $`\binom{n + 1 - r_b}{2} \le \sum_i (b_i - m_i) \le \sum_i (a_i - m_i)`$ for every strictly increasing $a \ge m$, where $r_b$ (`positiveWeightCount`) is the number of positive weights (`optimal_greedy_contact_bound`), and the explicit polynomials `greedyAttainmentPoly` ($`X^{m_i}`$ if $`b_i = m_i`$, else $`X^{m_i} + X^{b_i}`$; `exists_lt_greedyOrder_eq_of_lt`, `greedyAttainmentPoly_dvd_and_coeffs`) are linearly independent (`linearIndependent_greedyAttainmentPoly`), span $`\mathrm{span}_R\{X^{b_i}\}`$ (`span_greedyAttainmentPoly_eq_monomial_span`), have exact jump set $`\{b_i\}`$ (`finrank_greedyOrderFiltration`, `greedyOrderFiltration_jump_eq`, `finrank_greedyWeightFiltration`, `greedyWeightFiltration_le_orderFiltration`), and for any $L$ exceeding the last greedy order attain exact two-flag defect $`\sum_i (b_i - m_i)`$ (`greedyAttainment_twoFlag_defect_eq`).
- **Two-point rational normal curve forms, binomial-Vandermonde Taylor minors, & Browkin–Brzeziński plane curve:** For $a \ne b$, the degree $n$ polynomials `twoPointForm n a b j` $`= (X - a)^j(X - b)^{n-j}`$ (`twoPointForm_monic`, `twoPointForm_natDegree`, `twoPointForm_symm`) have exact vanishing orders $j$ at $a$ and $n - j$ at $b$ (`twoPointForm_exact_vanishing_at_left`, `twoPointForm_exact_vanishing_at_right`) and form a $k$-basis of `polyDegLE k n` (`mem_polyDegLE_iff_natDegree_le`, `polyDegLE_eq_monomial_span`, `finrank_polyDegLE`, `linearIndependent_twoPointForm`, `span_twoPointForm_eq_polyDegLE`). For the Taylor expansion at $`b = a + \varepsilon`$ (`twoPointForm_taylor_shift_eq`), the $`r \times r`$ binomial minor matrix `binomTaylorMatrix` ($`(u, l) \mapsto \binom{n - j_u}{l}`$) satisfies $`\det(\mathrm{binomTaylorMatrix}) \prod_{l < r} l! = \det(\mathrm{Vandermonde}(n - j_u))`$ over any commutative ring (`descFactorialPoly_eval_nat`, `binomTaylorMatrix_det_mul_superfactorial`) and is invertible for strictly increasing $`j_u \le n`$ in characteristic zero (`binomTaylorMatrix_det_ne_zero`, `twoPointTaylorMinorMatrix_det_eq`, `twoPointTaylorMinorMatrix_det_ne_zero`). Arithmetic capacity attainment $`(k(n+1) - n - 1)n = \binom{n+1}{2}(2k - 2) > 0`$ holds for all $`n \ge 1, k \ge 2`$ (`extremal_rnc_capacity_attainment`; the Zariski-open multi-pair general-position induction in arbitrary $n, k$ is not formalized in Lean, while in even dimension $`n = 2, k = 2`$ the explicit $q = 6$ forms `evenDimSixForms` from pairs $(0, 1)$ and $(2, 4)$ in $`\mathbb{P}^2`$ have all $`\binom{6}{3} = 20`$ ordered $`3 \times 3`$ determinants $\le -1$ and all $120$ distinct triples in general position via `evenDimSixMinorMatrix_det_ordered_neg` and `evenDimSixForms_general_position`). Finally, for every $N \ge 1$, the Browkin–Brzeziński coordinates `bbCoords` $`= [-t^{3N}, 3t^N(t^N - 1), 1]`$ satisfy $`X_0 + X_1 + X_2 = (1 - t^N)^3`$ (`bbCoord_sum_eq_cube`), $`X_1^3 = 27 X_0 X_2 (X_0 + X_1 + X_2)`$ (`bbCoord_lies_on_exceptional_cubic`), $\mathbb{Q}$-linear independence (`linearIndependent_bbCoords`, `linearIndependent_bbCoords_rat`, contrasted with `collinearTwoPoint_not_linearIndependent` for $`[t^N : -t^N : 1]`$), exact $`3 \times 3`$ Wronskian $`18 N^3 t^{4N - 3}(t^N - 1)`$ (`bbCoords_wronskian_eq`), and four-line capacity $`3N = \binom{3}{2}(N + 2 - 2) > N`$ (`bb_four_line_capacity_and_sharpness`). The standalone script `scripts/verify_logarithmic_jet_smith_defects.py` checks these identities and counterexamples.

---

## Relative `abc` All-Degrees Diagonal Deductions and Effective Subspace-to-Roth Bridges

In [RelativeAbcAndSubspaceBridges.lean](../ArithmeticJets/RelativeAbcAndSubspaceBridges.lean), the verbatim specification of `EffectiveSubspace` is formalized alongside `AbcInequalityRelative` and `AbcInequalityRationals` (from [AbcAndRidoutBridges.lean](../ArithmeticJets/AbcAndRidoutBridges.lean)), proving unconditional diagonal `SlopeOneWith` deductions, explicit tower computability, adelic height comparisons, and the $r = 2$ Subspace-to-Roth hyperplane height and Northcott finiteness bridge (leaving the underlying open `abc` and Subspace conjectures themselves open):

- **Diagonal $r = 1$ All-Degrees `SlopeOneWith` Deduction & Rational `abc` (`AbcInequalityRelative`):** Specializing `RelativeForm.RelativeAt 1 n C E` along the identity algebra $k := F$ (`Algebra.id F`, `Module.finrank F F = 1`) across every number field $F$ of arbitrary degree $[F : \mathbb{Q}]$ yields `ConstantSlope.AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (1 + 1 / ((n : ℝ) + 1) + C) C E` (`relativeAt_one_imp_allFieldsAt_tight`), and hence `AllFieldsAt (1 + 1 / ((n : ℝ) + 1)) (C + 2) C E` (`relativeAt_one_imp_allFieldsAt`, tight at $n = 0$ where $1 + 1/(0 + 1) + C = C + 2$) via $`0 \le \log|\mathrm{discr}(F)| / [F : \mathbb{Q}]`$ (`discrLogRatio_nonneg`). Consequently, the $r = 1$ slice of `FixedDegree.AbcRelativeFixedDegree` alone implies uniform all-degrees `SlopeOneWith diagSlopeOneB diagSlopeOneC diagSlopeOneE` (`abcRelativeFixedDegree_imp_slopeOneWith`). Moreover, `AllFieldsAt A B C E` is monotone in all four parameters (`allFieldsAt_mono`, `slopeOneWith_mono`, `slopeTwoWith_mono`), all explicit tower functions in `AbcInequalityRelative` are primitive recursive and computable (`primrec_relFixedConstC`, `primrec_relFixedConstE`, `primrec_slopeTwoExplicitC`, `primrec_slopeOneExplicitB`, `primrec_slopeOneExplicitC`, `computable_abcRelative_towers`), and specializing `AllFieldsAt (1 + ε) B C E` or `RelativeAt 1 n C E` at $F = \mathbb{Q}$ (`finrank ℚ ℚ = 1`, `discr ℚ = 1`) yields `AbcInequalityRationals.AbcStatement.NaturalInequalityAt` and `AbcInequalityFields.AbcStatement.SharpInequalityAt 1` (`allFieldsAt_imp_naturalInequalityAt`, `relativeAt_one_imp_naturalInequalityAt`).
- **`EffectiveSubspace` Computability, Adelic Heights, & $r = 2$ Subspace-to-Roth Hyperplane Finiteness:** A one-step power-threshold recurrence `log2Rec` (`log2Rec_eq_nat_log2`) proves `Primrec (Nat.log 2)` (`primrec_nat_log2`) and hence `Primrec` and `Computable` for `EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound` (`primrec_singleBound_uncurried`, `computable_singleBound_uncurried`, `primrec₂_singleBound`, `computable₂_singleBound`). For every nonzero $x : \mathrm{Fin}\;n \to K$, `relativeLogHeight x` agrees with `Height.mulHeight x` (`relativeLogHeight_eq_mulHeight`, `one_le_relativeLogHeight_of_ne_zero`, `affineHeight_eq_logHeight_div`) and vanishes at $x = 0$ (`relativeLogHeight_zero`), establishing unconditional nonnegativity of `infiniteNorm`, `finiteNorm`, `relativeLogHeight`, `affineHeight`, `formHeight`, and `listHeight` across all $n, R \ge 0$. At $r = 2$, for any $x : \mathrm{Fin}\;2 \to K$ with $x_0 \ne 0$, every nonzero orthogonal form $y$ ($y \cdot x = 0$) satisfies $y_1 \ne 0$, $x_1 / x_0 = -y_0 / y_1$, and the exact height identity `Height.logHeight₁ (x 1 / x 0) = (finrank ℚ K : ℝ) * affineHeight y` (`hyperplane_orth_ratio_logHeight₁_eq`, `hyperplane_orth_ratio_logHeight₁_le`), confining bounded-height hyperplane ratios to a Northcott-finite set (`finite_ratios_of_hyperplane_bound`) and proving that under `EffectiveSubspace.Statement`, for any $r = 2$ frame $(L, T, f_I, f_F)$, the entire set of projective ratios $x_1 / x_0 \in K$ of solutions ($x_0 \ne 0$) to the $r = 2$ Subspace inequality is finite (`effectiveSubspace_r2_imp_finite_approx_ratios`).
- **Lean 4 Kernel Declarations:** `relativeAt_one_imp_allFieldsAt_tight`, `relativeAt_one_imp_allFieldsAt`, `diagSlopeOneB`, `diagSlopeOneC`, `diagSlopeOneE`, `abcRelativeFixedDegree_imp_slopeOneWith`, `allFieldsAt_mono`, `slopeOneWith_mono`, `slopeTwoWith_mono`, `computable_abcRelative_towers`, `allFieldsAt_imp_naturalInequalityAt`, `relativeAt_one_imp_naturalInequalityAt`, `log2Rec`, `primrec_nat_log2`, `primrec_singleBound_uncurried`, `computable_singleBound_uncurried`, `primrec₂_singleBound`, `computable₂_singleBound`, `infiniteNorm_nonneg`, `infiniteNorm_pos_of_ne_zero`, `finiteNorm_nonneg`, `finiteNorm_pos_of_ne_zero`, `relativeLogHeight_eq_mulHeight`, `one_le_relativeLogHeight_of_ne_zero`, `relativeLogHeight_nonneg`, `affineHeight_eq_logHeight_div`, `affineHeight_nonneg`, `formHeight_nonneg`, `listHeight_nonneg`, `hyperplane_orth_ratio_logHeight₁_eq`, `hyperplane_orth_ratio_logHeight₁_le`, `finite_ratios_of_hyperplane_bound`, `effectiveSubspace_r2_imp_finite_approx_ratios`
- **Executable CI Verification:** [`scripts/verify_relative_abc_and_subspace.py`](../scripts/verify_relative_abc_and_subspace.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## 5. Variational Near-Critical Rigidity Constants $`C_\ast(k) < 9`$ & Sharp $`(X_r\log X_r)^{m+1}`$ Subsequence Gap Law

- **Context & Problem Solved:** Previous near-critical polynomial rigidity required $\log(1 + \lvert f(n)\rvert) \le L(n) - 9 S(n)$ ($S(x) = x^{1/(2k)}\sqrt{\log x}$) and had a non-uniform small $R$ step in the Brun–Titchmarsh increment lemma, while subsequence rigidity had a loose exponent $m + 2$. `@auditor` repaired small $R$ uniformity by endpoint monotonicity, solved the exact 3-parameter variational problem to replace $9$ by $`C_\ast(k) < 9`$ ($`C_\ast(2) = \sqrt{22 + 10\sqrt{5}} \approx 6.660381`$, $`C_\ast(4) = 3\sqrt{3} \approx 5.196152`$), and established the exact $`(X_r\log X_r)^{m+1}`$ subsequence gap phase transition.
- **Mathematical Statement:**
  1. **Variational Near-Critical Optimum:** For $k \ge 2$, define $`\Phi_k(x) = 2x + \frac{8x}{k(x^2 - 1)}`$ on $x > 1$. Its global minimum over $x > 1$ is $`C_\ast(k) = 2\sqrt{1 + u_k}(1 + \frac{4}{k u_k}) < 9`$ where $`u_k = \frac{2 + 2\sqrt{1 + 2k}}{k}`$. In particular, for all $x > 1$:

     ```math
     \Phi_2(x) \ge \sqrt{22 + 10\sqrt{5}} \approx 6.66038135 < \frac{667}{100} < 9, \qquad \Phi_4(x) \ge 3\sqrt{3} \approx 5.19615242 < 9,
     ```

     with equality at $x = \sqrt{2 + \sqrt{5}}$ and $x = \sqrt{3}$, respectively. Every admissible sequence satisfying $\log(1 + \lvert f(n)\rvert) \le L(n) - C S(n)$ for any fixed $`C > C_\ast(k)`$ is polynomial.
  2. **Subsequence Gap Phase Transition:** At scale $`\lambda X_r^{1/(m+1)}`$ ($`0 < \lambda < \lambda_{\mathrm{mat}}(m+1)`$), polynomial rigidity holds whenever $`X_{r+1} \le c_{m,\lambda}(X_r\log X_r)^{m+1}`$, whereas whenever $`X_{r+1} \ge C'_{m,\varepsilon}(X_r\log X_r)^{m+1}`$ the explicit Mahler series $`f(x) = \sum_{s=1}^\infty M_{X_s+1, m}\binom{x}{X_s+1} \in \mathcal{J}^m(\mathbb{Z}_{\ge 0}) \setminus \mathbb{Q}[x]`$ satisfies $`\log(1 + \max_{j \le X_{r+1}}\lvert f(j)\rvert) \le \varepsilon X_{r+1}^{1/(m+1)}`$ for all large $r$.
- **Proof Idea:** Writing $`\Phi_4(x) - 3\sqrt{3} = \frac{2(x - \sqrt{3})^2(x + \frac{2}{\sqrt{3}})}{x^2 - 1}`$ (or clearing $x^2 - 1 > 0$ and completing squares around $x^2 = 2 + \sqrt{5}$ for $k = 2$) gives a non-negative sum-of-squares certificate in the Lean 4 kernel without calculus approximations.
- **Lean 4 Kernel Declarations:** `nearCritObj`, `variational_k4_min`, `variational_k2_min`
- **Executable CI Verification:** `verify_achievement_5_variational_and_subseq_gap` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §4, Theorems 4.1(b) and 4.3

---

## Binomial-GCD Frobenius Flow Filtration, Three-Point Binomial Wronskian Image, and Extremal Function-Field Lifts

In [`ArithmeticJets/FrobeniusFiltrationAndLifts.lean`](../ArithmeticJets/FrobeniusFiltrationAndLifts.lean), we formalize two unconditionally verified pillars linking the binomial-GCD Frobenius determinant filtration $`B_d(n) := \gcd_{1 \le j \le d} \binom{n}{j}`$ and initial interval least common multiple $`L(d) := \mathrm{lcm}(1, \dots, d)`$ to three-point integer-valued polynomial Wronskians and function-field tangent multipliers:

1. **Unconditional Binomial-GCD Identity, Scholze Step Jumps, and Exact von Mangoldt Terminal Jump:**
   For all $`1 \le d`$ and $`1 \le n`$, $`B_d(n) = n / \gcd(n, L(d))`$. At every prime power $`p^k`$ ($`k \ge 1`$), the step ratio $`B_{p^k - 1}(n) / B_{p^k}(n)`$ equals $`p`$ if and only if $`k \le v_p(n)`$ (equivalently $`p^k \mid n`$), and equals $`1`$ when $`v_p(n) < k`$. At the terminal step $`d = n \ge 2`$, $`B_n(n) = 1`$ and $`\log(B_{n-1}(n) / B_n(n)) = \Lambda(n)`$.
2. **Three-Point Integer-Valued Polynomial Wronskian Image:**
   For every primitive positive triple $`a + b = c`$ ($`\gcd(a, b) = 1`$, $`a, b > 0`$) and every $`d \ge 2`$, the binomial Wronskian generator $`G(d) := \gcd_{2 \le j \le d} \lvert c\binom{a}{j} - a\binom{c}{j}\rvert`$ satisfies $`G(d) = abc / \gcd(abc, L(d))`$. Consequently, $`abc / \mathrm{rad}(abc)`$ lies in the Wronskian lattice of integer-valued polynomials of degree at most $`d`$ ($`G(d) \mid abc / \mathrm{rad}(abc)`$) if and only if $`p \le d`$ for every prime $`p \mid abc`$, while exact generator equality $`G(d) = abc / \mathrm{rad}(abc)`$ holds if and only if $`p \le d`$ for all $`p \mid abc`$ and $`d < p^2`$ whenever $`p^2 \mid abc`$.
3. **Function-Field Admissible Tangent Multiplier and Extremal Even Family:**
   For $`W_0 = cu - av \ne 0`$ and $`R = \mathrm{rad}(abc)`$, $`K = (abc / R) / \gcd(abc / R, \lvert W_0\rvert)`$ is the least positive multiplier satisfying $`(abc / R) \mid K W_0`$ and yields the universal bridge $`c / R \le K \lvert W_0\rvert / (ab)`$. Along the primitive even specialization $`(2m - 1)^2 + 8m = (2m + 1)^2`$ ($`m \ge 1`$) with derivative direction $`(u, v) = (2(2m - 1), 2(2m + 1))`$, $`W_0 = 4((2m)^2 - 1)`$ divides $`abc / R`$ exactly, giving $`K = 2m((2m)^2 - 1) / R`$, exact minimal Wronskian attainment $`K W_0 = abc / R`$, and exact equality $`c / R = K \lvert W_0\rvert / (ab)`$.

- **Lean 4 Kernel Declarations:** `lcmUpTo`, `binomGcd`, `binomGcd_eq_div_gcd`, `binomGcd_step_prime_pow`, `binomGcd_step_prime_pow_eq_iff`, `binomGcd_self`, `binomGcd_pred_self`, `log_binomGcd_terminal_jump`, `threePointBinomWronskian`, `threePointBinomWronskianGcd`, `threePointBinomWronskianGcd_eq`, `threePointBinomWronskianGcd_dvd_abc_div_rad_iff`, `exists_intValued_wronskian_eq_abc_div_rad_iff`, `threePointBinomWronskianGcd_eq_abc_div_rad_iff`, `threePointBinomWronskianGcd_eq_one_iff`, `liftMultiplier`, `isLeast_liftMultiplier`, `archimedean_radical_bridge`, `extremal_even_coprime_a_b`, `extremal_even_coprime_a_c`, `extremal_wronskian_eq`, `extremal_even_liftMultiplier_closed_form`, `extremal_even_attains_minimal_wronskian`, `extremal_even_archimedean_radical_eq`
- **Executable CI Verification:** [`scripts/verify_frobenius_filtration_and_lifts.py`](../scripts/verify_frobenius_filtration_and_lifts.py)

---

## Comparing the two rational injectivity thresholds

Let $T(x)=2^x$ and let $A$ be the supplied subspace constant `termsConst`. The [symbolic comparison](../ArithmeticJets/FueterThreshold.lean) proves unconditionally that applying $T$ six times to $421$ gives a number at most $A$. Thus the explicit injectivity statement implies the other statement's full rational injectivity clause at the strict threshold $24+2A$.

The [numerical definitions](../ArithmeticJets/FueterConstants.lean) retain the original recurrence. In dimension two, the index-zero term of the sum in `kappa37` selects rank one. There the tenth constant is at least $4^5-1$, so the sixteenth supplies at least $2^{421}$ to the twenty-second. The block size preserves this bound. Three exponential layers in the size argument and two in the auxiliary constant give five further iterations. This avoids evaluating the tower.

Under `FueterPolyaExplicit.Statement`, the full rational case is therefore equivalent to the assertion that no bivariate polynomial over the rationals is a bijection from rational pairs to the rationals. The explicit statement and this no-bijection assertion both remain open.

- **Lean 4 Kernel Declarations:** `kappa10_seed`, `kappa2_lower`, `kappa22_seed`, `tower_mono`, `blockSize_lower`, `constantZero_tower`, `kappa37_lower`, `sumOfTwoBounds_lower`, `termsConst_lower`, `kappa41_tower`, `tower_le_termsConst`, `rational_injectivity_of_explicit`, `rationalCase_iff_of_explicit`
- The function `verify_fueter_threshold` checks the dimension-two indices, rank-one seed and multiplier bounds.

---

## Three local derivative conditions and the exact lattice image

[HeightControl](../ArithmeticJets/HeightControl.lean) isolates the height argument in Mason–Stothers. On a primitive nonzero triple with nonvanishing Wronskian, require the three Wronskian presentations to agree, simple logarithmic poles, and $h(Dx)\le h(x)+\eta H+C$ when $D x\ne0$, where $H$ is the maximum input height. For an additive height on nonzero products with triangle cost $\tau$ and $\eta<1$, `abc_exponent` gives

$$
e^H\le e^{(C+\tau)/(1-\eta)}\left(e^{h(\mathrm{rad}(abc))}\right)^{1/(1-\eta)}.
$$

The polynomial instance `polynomial_control` gives the sharp one-degree saving outside the inseparable case. The existing `mason_stothers` uses that instance. The integer instance `integer_bound` has $\tau=\log 2$. Even the Wronskian identity on every $(1,n,n+1)$ forces a single integer-valued operator to be linear on positive inputs (`one_branch_linear`, `no_fixed_scalar`).

For a primitive positive triple let $A,B,C$ generate the possible prime-deformation derivative values at $a,b,c$ respectively. [PastenImage](../ArithmeticJets/PastenImage.lean) proves that the additive deformations attain exactly the Wronskians in

$$
\frac{\gcd(cAB,bAC,aBC)}{\gcd(A,B,C)}\mathbb Z .
$$

The result `step_dvd_iff` includes the rank-one boundary and the zero image at $(1,1,2)$. The proof uses a three-variable Bézout identity in `plane_image` and disjoint prime supports in `three_values`. The [candidate report](DerivativeCandidates.md) separates this image from the minimum metric cost and records which conditions remain open. The [independent verification](../scripts/verify_abc_candidates.py) is part of the achievement suite.

---

## Pasten's multiplicative prime-deformation derivatives and full-exponent rational `abc` equivalence

For any prime-weight assignment $`\psi : \mathbb{N} \to \mathbb{Z}`$, the [multiplicative prime-deformation formalism](../ArithmeticJets/PastenLogDerivativeAbc.lean) defines $`D_\psi(n) = \sum_{p \in \mathrm{primeFactors}(n)} v_p(n)\,(n / p)\,\psi(p)`$ and proves exact Leibniz multiplicativity $`D_\psi(mn) = m D_\psi(n) + n D_\psi(m)`$ for $`m, n \ne 0`$, prime and prime-power evaluations $`D_\psi(p^k) = k p^{k - 1}\psi(p)`$, and local valuation divisibility $`p^{v_p(n) - 1} \mid D_\psi(n)`$. For every primitive positive triple $`a + b = c`$ ($`\gcd(a, b) = 1`$, $`a, b > 0`$) and every additive deformation $`D_\psi(a) + D_\psi(b) = D_\psi(c)`$, the arithmetic Wronskian $`W_\psi(a, b) = a D_\psi(b) - b D_\psi(a)`$ satisfies $`(abc / \mathrm{rad}(abc)) \mid W_\psi(a, b)`$ in $`\mathbb{Z}`$. Whenever $`W_\psi(a, b) \ne 0`$ and $`S`$ contains the prime factors of $`ab`$,

$$
\frac{c}{\mathrm{rad}(abc)} \le \bigl(\Omega(a) + \Omega(b)\bigr)\,\sup_{p \in S}\frac{\lvert\psi(p)\rvert}{p}.
$$

At the trivial triple $`(1, 1, 2)`$, $`D_\psi(1) = 0`$ forces $`W_\psi(1, 1) = 0`$ for every $`\psi`$, confirming that the threshold $`c \ge 3`$ for nondegenerate deformations is sharp.

On the converse side, for every $`x \ge 2`$ the image of $`D_\psi(x)`$ over assignments supported on the prime factors of $`x`$ is generated by $`g_x = \gcd_{p \mid x}\bigl(v_p(x)(x / p)\bigr)`$, which satisfies $`(x / \mathrm{rad}(x)) \mid g_x \mid (x / \mathrm{rad}(x))\prod_{p \mid x} v_p(x)`$. Using the cross-cancellation identity $`w_p(x)(v_{p_\ast}(x)\,p) = w_{p_\ast}(x)(v_p(x)\,p_\ast)`$ to reduce Bézout coefficients modulo $`v_{p_\ast}(x)\,p`$ (rather than modulo $`p`$, which already fails at $`x = 72`$, $`u = 2`$) realizes every multiple $`g_x u`$ with logarithmic norm at most $`\lvert g_x u\rvert / x + \Omega(x)`$. Combining this realization on the pairwise disjoint prime supports of $`a, b, c`$ with a discrete box pigeonhole modulo $`g_c`$ on $`[0, \lfloor a / g_a\rfloor + 1] \times [0, \lfloor 2 g_a g_c / a\rfloor + 1]`$ avoiding the Wronskian-collinear line constructs, for every primitive triple with $`c \ge 3`$, an additive prime deformation with $`W_\psi(a, b) \ne 0`$ and

$$
\sup_{p \mid abc}\frac{\lvert\psi(p)\rvert}{p} \le 2\,\frac{c}{\mathrm{rad}(abc)}\prod_{p \mid abc} v_p(abc) + 1 + 3\,\Omega(abc).
$$

Together with the elementary subpolynomial bounds for $`\Omega(x)`$ and $`\prod_{p \mid x} v_p(x)`$, this proves the two-sided equivalence $`\mathrm{PastenDeformConjecture}(\theta) \iff \mathrm{AbcExponentConjecture}(\theta)`$ (and equivalently $`\mathrm{PastenLogCostConjecture}(\theta) \iff \mathrm{AbcExponentConjecture}(\theta)`$ for the infimum cost `minLogDeformCost`) across the full exponent range $`\theta \in [0, 1)`$. Specializing to $`\theta = 0`$ characterizes the open rational `abc` conjecture (`RationalAbcConjecture`) by subpolynomial growth $`O_\varepsilon(c^\varepsilon)`$ of the minimal nondegenerate logarithmic prime-deformation norm; both `RationalAbcConjecture` and `AbcExponentConjecture` remain open conjectures.

- **Lean 4 Kernel Declarations:** `ArithmeticJets.PastenLogDerivativeAbc.pastenDeriv`, `ArithmeticJets.PastenLogDerivativeAbc.pastenDeriv_prime`, `ArithmeticJets.PastenLogDerivativeAbc.pastenDeriv_prime_pow`, `ArithmeticJets.PastenLogDerivativeAbc.pastenDeriv_mul`, `ArithmeticJets.PastenLogDerivativeAbc.pow_pred_factorization_dvd_pastenDeriv`, `ArithmeticJets.PastenLogDerivativeAbc.pastenWronskian`, `ArithmeticJets.PastenLogDerivativeAbc.pastenWronskian_one_one`, `ArithmeticJets.PastenLogDerivativeAbc.div_naturalRadical_dvd_pastenWronskian`, `ArithmeticJets.PastenLogDerivativeAbc.logNormOn`, `ArithmeticJets.PastenLogDerivativeAbc.c_div_rad_le_bigOmega_mul_logNormOn`, `ArithmeticJets.PastenLogDerivativeAbc.derivGcd`, `ArithmeticJets.PastenLogDerivativeAbc.div_naturalRadical_dvd_derivGcd`, `ArithmeticJets.PastenLogDerivativeAbc.derivGcd_dvd_div_rad_mul_prod_factorization`, `ArithmeticJets.PastenLogDerivativeAbc.pasten_image_eq_multiples`, `ArithmeticJets.PastenLogDerivativeAbc.exists_small_pastenDeriv_eq`, `ArithmeticJets.PastenLogDerivativeAbc.wronskian_collinear_box_card_le`, `ArithmeticJets.PastenLogDerivativeAbc.exists_nondegenerate_box_pair`, `ArithmeticJets.PastenLogDerivativeAbc.exists_nondegenerate_pasten_deformation`, `ArithmeticJets.PastenLogDerivativeAbc.bigOmega_le_rpow`, `ArithmeticJets.PastenLogDerivativeAbc.prod_factorization_le_rpow`, `ArithmeticJets.PastenLogDerivativeAbc.minLogDeformCost`, `ArithmeticJets.PastenLogDerivativeAbc.PastenDeformConjecture`, `ArithmeticJets.PastenLogDerivativeAbc.PastenLogCostConjecture`, `ArithmeticJets.PastenLogDerivativeAbc.AbcExponentConjecture`, `ArithmeticJets.PastenLogDerivativeAbc.RationalAbcConjecture`, `ArithmeticJets.PastenLogDerivativeAbc.pastenLogCostConjecture_iff_deformConjecture`, `ArithmeticJets.PastenLogDerivativeAbc.pasten_deform_iff_abc_exponent`, `ArithmeticJets.PastenLogDerivativeAbc.pasten_logCost_iff_abc_exponent`, `ArithmeticJets.PastenLogDerivativeAbc.pasten_log_derivative_iff_rational_abc`
- **Executable Verification:** [`scripts/verify_pasten_log_derivative_abc.py`](../scripts/verify_pasten_log_derivative_abc.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)) checks Leibniz multiplicativity, local prime-power and Wronskian divisibility, negative sharpness witnesses (`(1, 1, 2)`, non-additive `(3, 5, 8)`, non-coprime `(6, 12, 18)`, and `x = 72, u = 2` naive modulo $`p`$ failure), the simultaneous Bézout–pigeonhole construction across primitive triples, exponent transformations for $`\theta \in [0, 1)`$, and exact 1-to-1 `AuditAxioms.lean` `#print axioms` coverage.

---

## Pasten supremum-norm versus logarithmic-norm separation and the two-branch $`1/2 + \varepsilon`$ box-injection bound

Extending [`ArithmeticJets/PastenLogDerivativeAbc.lean`](../ArithmeticJets/PastenLogDerivativeAbc.lean) with definitional agreement on `pastenDeriv`, `pastenWronskian`, `pastenLogNormOn`, `minLogDeformCost`, and `RationalAbcConjecture`, [`ArithmeticJets/PastenSupNormSeparation.lean`](../ArithmeticJets/PastenSupNormSeparation.lean) compares the unweighted prime-deformation supremum norm $`\sup_{p \in S}\lvert\psi(p)\rvert`$ (`pastenSupNormOn`, infimum cost `minSupDeformCost`) against the logarithmic prime-deformation norm $`\sup_{p \in S}\lvert\psi(p)\rvert / p`$ (`pastenLogNormOn`, infimum cost `minLogDeformCost`). On any finite set of primes $`S`$, $`2\,\mathrm{pastenLogNormOn}(\psi, S) \le \mathrm{pastenSupNormOn}(\psi, S)`$, and whenever every $`p \in S`$ satisfies $`0 < p`$ and $`p^2 \le c`$, $`\mathrm{pastenSupNormOn}(\psi, S) \le c^{1/2}\,\mathrm{pastenLogNormOn}(\psi, S)`$.

1. **Unconditional Squarefree Semiprime Separation (`1 + 2 P = q₁ q₂`):** For any primes $`P, q_1, q_2`$ satisfying $`q_1 < q_2`$ and $`1 + 2 P = q_1 q_2`$ (which forces $`3 \le q_1`$, $`5 \le q_2`$, $`7 \le P`$, and pairwise distinctness of $`S = \{2, P, q_1, q_2\}`$), the explicit witness $`\psi(2) = 0`$, $`\psi(q_1) = 0`$, $`\psi(q_2) = 2`$, $`\psi(P) = q_1`$ is additive with $`W_\psi(1, 2 P) = 2 q_1 \ne 0`$ and achieves $`\mathrm{pastenLogNormOn}(\psi, S) = \max(2 / q_2, q_1 / P) < 3 / q_2 < 1`$, while every nondegenerate deformation satisfies $`1 / (4 P) \le \mathrm{pastenLogNormOn}(\psi, S)`$ (so $`0 < \mathrm{minLogDeformCost}(1, 2 P, q_1 q_2) \le 3 / q_2`$). Conversely, for every nondegenerate additive deformation $`\psi`$, a three-stage elimination from $`(q_1 q_2)\psi(2) = 2 q_2 \psi(q_1) + 2 q_1 \psi(q_2) + \psi(2) - 4 \psi(P)`$ forces $`\psi(2) = 0`$, then $`\psi(q_1) = 0`$, and finally $`2 \psi(P) = q_1 \psi(q_2) \ne 0`$ (hence $`2 \mid \psi(q_2)`$ and $`q_1 \le \lvert\psi(P)\rvert`$) whenever $`\mathrm{pastenSupNormOn}(\psi, S) \le B_\ast`$, where

$$
B_\ast = \min\!\left(\left\lfloor\frac{q_1 q_2 - 1}{2(q_1 + q_2) + 5}\right\rfloor,\ \left\lfloor\frac{q_2 - 1}{q_1 + 2}\right\rfloor,\ \left\lfloor\frac{q_1 + 1}{2}\right\rfloor\right).
$$

Because $`\mathrm{pastenSupNormOn}(\psi, S)`$ is an integer, this yields $`B_\ast + 1 \le \mathrm{minSupDeformCost}(1, 2 P, q_1 q_2)`$ and

$$
\frac{q_2}{3}\,(B_\ast + 1) \le \frac{\mathrm{minSupDeformCost}(1, 2 P, q_1 q_2)}{\mathrm{minLogDeformCost}(1, 2 P, q_1 q_2)}.
$$

When $`q_1(q_1 + 2) \le q_2`$, the cost ratio is bounded below linearly by $`q_1 q_2 / 9`$; under the same hypothesis $`q_1(q_1 + 2) \le q_2`$ together with $`(q_1 q_2)^\alpha \le q_1 \le 2(q_1 q_2)^\alpha`$, `semiprime_power_scaled_exponent_transfer` proves $`\mathrm{minSupDeformCost} \ge (q_1 q_2)^\alpha / 3`$ whereas $`\mathrm{minLogDeformCost} \le 6(q_1 q_2)^{\alpha - 1}`$. Kernel `norm_num` certificates verify cost ratio $`\ge 170307`$ at $`(P, q_1, q_2) = (505709, 97, 10427)`$ ($`B_\ast = 48`$) and $`\ge 1023148 > 10^6`$ at $`(P, q_1, q_2) = (3051173, 167, 36541)`$ ($`B_\ast = 83`$; above the Stage-1 barrier $`B_\ast = 83`$, unlocking $`\psi(2) = 1`$ permits $`\|\psi\|_\infty = 110 < 167 = q_1`$ via $`\psi = (1, 83, 110, 50)`$).

2. **Two-Branch $`c^{1/2 + \varepsilon}`$ Box-Injection Bound and Per-Prime Proth Lower Bound at $`a = 1`$:** For any positive weights $`w_1, w_2, M, P`$ with $`z = M P`$ and $`B = \lfloor\sqrt{w_1 + w_2}\rfloor + \lfloor(w_1 + w_2) / P\rfloor + M + 2`$, mapping $`[0, B]^2`$ to its residue modulo $`M`$ and its quotient on division by $`\min(M B, z)`$ produces a nonzero pair $`(u_1, u_2)`$ and multiplier $`u_z`$ with $`\lvert u_1\rvert, \lvert u_2\rvert, \lvert u_z\rvert \le B`$, $`w_1 u_1 + w_2 u_2 = M u_z`$, and $`\lvert M u_z\rvert < z`$. Consequently, for every coprime two-branch triple $`a + b = c`$ with $`2 \le a`$ and $`2 \le b`$:
   - **Unconditional Large-Prime Regime (`exists_supNorm_le_sqrt_of_large_prime`):** If any prime factor $`P \mid abc`$ satisfies $`c < P^2`$, a nondegenerate additive three-prime deformation exists unconditionally with $`\mathrm{pastenSupNormOn}(\psi, S) \le \bigl(2\,\Omega(abc) + 2\bigr)\,c^{1/2}`$.
   - **Conditional Combined Bound (`rationalAbc_imp_twoBranchSupNorm_half`):** Combining the unconditional large-prime box construction with smooth-support $`c^{1/2}`$ transfer in the complementary regime $`\forall p \mid abc,\ p^2 \le c`$ proves that under the open `RationalAbcConjecture` (or equivalently `PastenDeformConjecture 0`), for every $`\varepsilon > 0`$ there exists $`C > 0`$ such that $`\mathrm{minSupDeformCost}(a, b, c) \le C\,c^{1/2 + \varepsilon}`$ across all coprime triples with $`2 \le a`$ and $`2 \le b`$. Both `RationalAbcConjecture` and `TwoBranchSupNormConjecture (1 / 2)` remain open conjectures.
   - **Per-Prime Proth Lower Bound at $`a = 1`$ (`proth_prime_supNorm_ge_div_six`, `proth_prime_minSupDeformCost_ge_div_six`):** For each individual $`k \ge 1`$ such that $`P = 1 + 3 \cdot 2^k`$ is prime, $`\mathrm{rad}(1 \cdot (3 \cdot 2^k) \cdot P) = 6 P > P`$, and $`D_\psi(3 \cdot 2^k) = 2^{k - 1}(3 k \psi(2) + 2 \psi(3)) = \psi(P) \ne 0`$ forces the unconditional per-prime lower bound $`\mathrm{pastenSupNormOn}(\psi, S) \ge 2^{k - 1} = (P - 1) / 6`$ (hence $`\mathrm{minSupDeformCost}(1, 3 \cdot 2^k, P) \ge (P - 1) / 6`$) for every nondegenerate additive deformation. Refuting an asymptotic $`O_\varepsilon(c^{1/2 + \varepsilon})`$ bound at $`a = 1`$ via this family would follow from the existence of infinitely many primes of the form $`1 + 3 \cdot 2^k`$, which remains an open problem and is not claimed here.

- **Lean 4 Kernel Declarations:** `ArithmeticJets.PastenSupNormSeparation.pastenLogNormOn`, `ArithmeticJets.PastenSupNormSeparation.pastenSupNormOn`, `ArithmeticJets.PastenSupNormSeparation.pastenSupNormOn_eq_natCast`, `ArithmeticJets.PastenSupNormSeparation.two_mul_pastenLogNormOn_le_pastenSupNormOn`, `ArithmeticJets.PastenSupNormSeparation.supNormOn_le_rpow_half_mul_logNormOn`, `ArithmeticJets.PastenSupNormSeparation.minLogDeformCost`, `ArithmeticJets.PastenSupNormSeparation.minSupDeformCost`, `ArithmeticJets.PastenSupNormSeparation.two_mul_minLogDeformCost_le_minSupDeformCost`, `ArithmeticJets.PastenSupNormSeparation.semiprime_triple_bounds`, `ArithmeticJets.PastenSupNormSeparation.semiprimeLogWitness`, `ArithmeticJets.PastenSupNormSeparation.semiprimeLogWitness_additive`, `ArithmeticJets.PastenSupNormSeparation.semiprimeLogWitness_wronskian`, `ArithmeticJets.PastenSupNormSeparation.semiprimeLogWitness_logNorm_bounds`, `ArithmeticJets.PastenSupNormSeparation.semiprime_minLogDeformCost_bounds`, `ArithmeticJets.PastenSupNormSeparation.semiprimeSupThreshold`, `ArithmeticJets.PastenSupNormSeparation.semiprime_stage1_psi_two_eq_zero`, `ArithmeticJets.PastenSupNormSeparation.semiprime_stage2_psi_q1_eq_zero`, `ArithmeticJets.PastenSupNormSeparation.semiprime_stage3_supNorm_ge_q1`, `ArithmeticJets.PastenSupNormSeparation.semiprime_supNorm_gt_threshold`, `ArithmeticJets.PastenSupNormSeparation.semiprime_minSupDeformCost_ge`, `ArithmeticJets.PastenSupNormSeparation.semiprime_sup_div_log_ratio_ge`, `ArithmeticJets.PastenSupNormSeparation.semiprime_unbalanced_linear_ratio_ge`, `ArithmeticJets.PastenSupNormSeparation.semiprime_power_scaled_exponent_transfer`, `ArithmeticJets.PastenSupNormSeparation.medium_semiprime_sup_log_ratio_certificate`, `ArithmeticJets.PastenSupNormSeparation.record_semiprime_sup_log_ratio_gt_million`, `ArithmeticJets.PastenSupNormSeparation.exists_two_prime_box_collision`, `ArithmeticJets.PastenSupNormSeparation.exists_supNorm_le_sqrt_of_large_prime`, `ArithmeticJets.PastenSupNormSeparation.proth_prime_supNorm_ge_div_six`, `ArithmeticJets.PastenSupNormSeparation.proth_prime_minSupDeformCost_ge_div_six`, `ArithmeticJets.PastenSupNormSeparation.TwoBranchSupNormConjecture`, `ArithmeticJets.PastenSupNormSeparation.rationalAbc_imp_twoBranchSupNorm_half`, `ArithmeticJets.PastenSupNormSeparation.rationalAbc_imp_twoBranch_minSupCost_half`, `ArithmeticJets.PastenSupNormSeparation.pastenDeformZero_imp_twoBranchSupNorm_half`
- **Executable Verification:** [`scripts/verify_pasten_sup_norm_separation.py`](../scripts/verify_pasten_sup_norm_separation.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)) checks 88 squarefree semiprime triples $`1 + 2 P = q_1 q_2`$, small-box brute-force Stage 1–3 elimination on 10 semiprime triples with $`B_\ast \in \{0, 1\}`$ (at most 81 vectors per box), the $`(3051173, 167, 36541)`$ million-scale record and Stage-1 barrier witness, the 2D box-injection construction across 4,859 coprime two-branch triples, the per-prime Proth lower bound for $`k \in \{1, 2, 5, 6, 8, 12\}`$ (with direct box enumeration for $`k \le 2`$), and exact 1-to-1 `AuditAxioms.lean` `#print axioms` coverage.

---

## Testing Dedekind quotients on maximal subfields

The [maximal subfield reduction](../ArithmeticJets/DedekindMaximal.lean) proves that the
quotient conjecture for all extensions of number fields is equivalent to the following test.
Take number fields $A$ and $B$ in a fixed algebraic closure of the rationals.
Suppose $A$ is a maximal proper subfield of $B$. There must exist an entire function $g$ satisfying
$g(s)\zeta_A(s)=\zeta_B(s)$ whenever $\Re(s)>1$. The index of such a pair can be composite.

A field isomorphism transports integral ideals and preserves their norms via isomorphisms
of the quotient rings. The Dirichlet coefficients therefore agree. Embed the larger field
in the fixed closure and restrict the embedding to the smaller one. Every proper split of
the resulting interval decreases the difference of the absolute degrees on both sides.
Multiplying the two entire factors proves the induction step without dividing at any zeros.
Existence for maximal pairs and the separate compositum conjecture remain open.

- The Lean declarations are `ideal_count_eq`, `zeta_eq`, `degree_lt`, `factor_of_le` and `quotient_iff_maximal`.
- The [CI replay](../scripts/verify_achievements.py) checks Gaussian ideal conjugation through norm 400 and recovers every subgroup interval of $A_4$ from covers, including four of index four.

---

## Verbatim `SkolemProblem` 7-to-3 / 7-to-2 statement reductions & `ExtendedRiemannHypothesis` bridges

In [SkolemAndErhReductions.lean](../ArithmeticJets/SkolemAndErhReductions.lean), importing and bridging [ExplicitBounds.lean](../ArithmeticJets/ExplicitBounds.lean), [SkolemProblem.lean](../ArithmeticJets/SkolemProblem.lean), and [RationalERH.lean](../ArithmeticJets/RationalERH.lean), the verbatim root specification namespaces `SkolemProblem` (`AbcStatement.tower`, `Arithmetic.Roth.Subspace`, and the 7-conjunct `SkolemProblem.Statement`) and `ExtendedRiemannHypothesis` (`ExtendedRiemannHypothesis.Statement`) are formalized without `sorry` or `decide` and linked to their structural reductions:

- **`SkolemProblem` Computability & 7-to-3 / 7-to-2 Top-Level Reductions:** Constructor-matched boolean predicates `nonnegBool` and `isZeroBool` on $\mathbb{Z}$ (`nonnegBool_eq_true_iff`, `isZeroBool_eq_true_iff`, `primrec_nonnegBool`, `primrec_isZeroBool`) avoid `decide`, while primitive-recursion combinators establish `Primrec` and `Computable` for `AbcStatement.tower`, `torsionBound`, `skolemPeriod`, `skolemExplicit`, `signsExplicit`, `recSeqList`, `recurrenceStep`, and `listRecurrence` across arbitrary integer lists, proving Conjunct 4 (`computable_skolemExplicit_holds : computable_skolemExplicit`) unconditionally. Furthermore, `skolemZerosPeriodic_imp_skolemZeroSet` constructs the computable finite exception-and-progression table from `skolemZerosPeriodic_explicit`, `skolemZeroSet_imp_skolemDecidable` proves `SkolemZeroSet → SkolemDecidable` directly by testing non-emptiness of either table list (valid even for degenerate progression step $0$), `skolemBound_imp_skolemDecidable` proves `skolemBound_explicit → SkolemDecidable`, and `positivityFinite_imp_positivityDecision` proves `PositivityFiniteWith signsExplicit → positivityDecision`, reducing `SkolemProblem.Statement` from 7 conjuncts to 3 (`skolemProblem_statement_iff`) and — via `skolemZerosPeriodic_imp_skolemBound` — to 2 (`skolemProblem_statement_iff_two`). The remaining effective periodicity and positivity bounds `skolemBound_explicit`, `skolemZerosPeriodic_explicit`, and `positivity_explicit` remain open.
- **`ExtendedRiemannHypothesis` Entire Continuation Uniqueness & Classical RH Specialization:** By analytic continuation around $s = 2$, `regularized_continuation_unique` proves that for any number field $F$, any two entire functions $Z_1, Z_2 : \mathbb{C} \to \mathbb{C}$ agreeing with $(s - 1)\zeta_F(s)$ on $\mathrm{Re}(s) > 1$ coincide everywhere on $\mathbb{C}$. At $F = \mathbb{Q}$, every entire witness equals `ArithmeticJets.RationalERH.regularized` (`regularized_rat_unique`), taking value $1$ at $s = 1$ and $(s - 1)\zeta(s)$ for $s \ne 1$ (`regularized_rat_eval`), so `ExtendedRiemannHypothesis.Statement` unconditionally implies Mathlib's `RiemannHypothesis` (`statement_imp_riemannHypothesis`), confines every zero of `riemannZeta` in the open critical strip $0 < \mathrm{Re}(s) < 1$ to $\mathrm{Re}(s) = 1/2$ (`statement_imp_critical_strip_zeros`), and splits into `RiemannHypothesis` plus quotient-zero localization whenever entire Dedekind zeta quotients over $\mathbb{Q}$ exist (`statement_iff_rh_of_dedekind_quotients`). `ExtendedRiemannHypothesis.Statement` and `RiemannHypothesis` themselves remain open.
- **Lean 4 Kernel Declarations:** `nonnegBool`, `isZeroBool`, `nonnegBool_eq_true_iff`, `isZeroBool_eq_true_iff`, `primrec_nonnegBool`, `primrec_isZeroBool`, `computable_skolemExplicit_holds`, `primrec_recurrenceStep`, `primrec_listRecurrence`, `skolemZerosPeriodic_imp_skolemZeroSet`, `skolemZeroSet_imp_skolemDecidable`, `skolemBound_imp_skolemDecidable`, `skolemZerosPeriodic_imp_skolemBound`, `positivityFinite_imp_positivityDecision`, `skolemProblem_statement_iff`, `skolemProblem_statement_iff_two`, `regularized_continuation_unique`, `regularized_rat_unique`, `regularized_rat_eval`, `statement_imp_riemannHypothesis`, `statement_imp_critical_strip_zeros`, `statement_iff_rh_of_dedekind_quotients`
- **Executable CI Verification:** [`scripts/verify_skolem_and_erh.py`](../scripts/verify_skolem_and_erh.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Dedekind zeta and its quotients

For every number field $K$ and $\Re(s)>1$, Lean proves

$$
\zeta_K(s)=\prod_{\mathfrak p}(1-(N\mathfrak p)^{-s})^{-1}\ne 0.
$$

The [proof](../ArithmeticJets/DedekindEuler.lean) groups ideals by norm and then removes
multiples of each prime ideal in a finite set. Every nonunit ideal eventually disappears.
Dominated convergence gives a limit of one for the sieved sum. This proves nonvanishing
before any division by the zeta function.

Both $\zeta_K/\zeta_k$ and $\zeta_{KM}\zeta_{K\cap M}/(\zeta_K\zeta_M)$ are holomorphic
on this half-plane. The [quotient equations](../ArithmeticJets/DedekindQuotient.lean)
are equivalent to entire continuation of the respective ratios. Any continuous extension of
$(s-1)\zeta_K(s)$ takes the nonzero residue at one. Thus its positive-real-part zeros
need only be tested in $0<\Re(s)\le 1$ with $s\ne 1$. Entire continuation and the
critical-line assertion remain open here.

- **Lean 4 Kernel Declarations:** `ideal_sieve`, `dedekind_hasProd`, `dedekind_ne_zero`, `quotient_differentiableOn`, `compositum_differentiableOn`, `quotient_iff`, `compositum_iff`, `regularized_at_one`, `erh_zeros_iff`
- The [CI replay](../scripts/verify_achievements.py) compares Gaussian ideal counts through norm 225 after removing a ramified prime, each prime over 5, and the inert prime over 3.

---

## Integral conformal radius, continued-fraction univalence, and Diophantine stabilization

In [IntegralConformalRadius.lean](../ArithmeticJets/IntegralConformalRadius.lean), the admissible integral conformal radius $\rho(E)$ (`integralConformalRadius`) of real subsets $E \subseteq \mathbb{R}$ under monic integer Laurent expansions $`G(t) = t^{-1} + b_0 + \sum_{j=1}^M b_j t^j`$ injective on punctured disks $`0 < \lVert t \rVert < r`$ is formalized and linked to continued-fraction convergents, Roth pairs, and minimal-Wronskian `abc` triples. By definition, `AdmissibleIntegralRadius` ($\rho$) imposes injectivity and image avoidance together with both Grönwall's area inequality $`\sum_{j=1}^M j b_j^2 r^{2j} \le (r^2)^{-1}`$ and the Faber center bound $`\forall x \in E,\, \lvert x - b_0 \rvert \le 2/r`$ as explicit clauses (`slitConformalRadius` $\rho_1$ and `gronwallConformalRadius` $\rho_{\mathrm{Gron}}$ likewise impose Grönwall's inequality directly); the classical complex-analytic derivation of those two inequalities from univalence is not formalized here:

- **Joukowski Slit Univalence & Exact $`r > 1`$ / $`r = 1`$ Grönwall Rigidity:** For $L > 0$ and $`0 < r \le 1/L`$, $`J(m, L)(t) = t^{-1} + m + L^2 t`$ is injective on `puncturedDisk` $r$ (`joukowskiMap_injOn`), omits the real interval $[m - 2L, m + 2L]$ (`joukowskiMap_avoids_slit`), and satisfies Grönwall's area inequality with equality at $r = 1/L = 4/(v - u)$ (`joukowski_gronwall_le_and_eq`, `joukowski_interval_extremal`). For degree $M \le 1$ maps $`t^{-1} + b_0 + b_1 t`$ with $0 < r$, assuming the Grönwall bound $`b_1^2 r^2 \le (r^2)^{-1}`$ and omission of $x$ on `puncturedDisk` $r$, elementary quadratic preimage algebra derives the Faber center bound $`\lvert x - b_0 \rvert \le 2/r`$ without the analytic Faber square-root argument (`intSlitMap_avoids_imp_abs_sub_le`). Consequently, for every bounded subset $`E \subseteq [A, B]`$ containing two distinct points $`u \ne v \in E`$, the degree $1$ slit radius `slitConformalRadius` ($\rho_1$), the admissible radius `integralConformalRadius` ($\rho$), and the pure Grönwall-sum radius `gronwallConformalRadius` ($\rho_{\mathrm{Gron}}$) satisfy $`\rho_1(E) \le \rho(E) \le \rho_{\mathrm{Gron}}(E)`$ (`slitConformalRadius_le_integralConformalRadius`). On $\{r \ge 1\}$, Grönwall's sum alone forces $b_j = 0$ for all $j \ge 1$ when $r > 1$ (`gronwall_coeff_eq_zero_of_one_lt`, `gronwall_rigidity_of_one_lt`) and forces $b_j = 0$ ($j \ge 2$) with $`b_1 \in \{-1, 0, 1\}`$ at $r = 1$ (`gronwall_coeff_classification_at_one`), where $b_1 = 1$ omits $[b_0 - 2, b_0 + 2]$ (`intSlitMap_one_avoids_iff`) while $b_1 = -1$ hits every $`x \in \mathbb{R} \setminus \{b_0\}`$ inside `puncturedDisk` $1$ (`intSlitMap_neg_one_hits_ne`, `intSlitMap_neg_one_not_avoids_two_points`); thus all three admissibility predicates coincide identically on $\{r \ge 1\}$ (`admissibleSlit_iff_gronwall_of_one_le`, `admissibleIntegral_iff_gronwall_of_one_le`).
- **Continued-Fraction Convergent Univalence & Next-Partial-Quotient Dichotomy:** For $0 < s < c$, $\alpha \ne a/c$, $`y = \frac{1}{c^2(a/c - \alpha)} - \frac{s}{c}`$, and $`E = \{-s/c, y\}`$, all three conformal radii satisfy $`\rho(E) \le 1 \iff y \notin (-2, 1)`$ (`twoPoint_conformalRadius_le_one_iff`, `cfPair_conformalRadius_le_one_iff`). For any continued-fraction convergent frame (`ConvergentFrame`, with $`0 < q_{k-1} < q_k`$, $`p_{k-1} q_k - p_k q_{k-1} = (-1)^k \in \{1, -1\}`$, and complete quotient $`\alpha_{k+1} > 1`$), the modular inverse $`s \in (0, q_k)`$ of $`p_k`$ modulo $`q_k`$ equals $`q_k - q_{k-1}`$ in the even case ($`y = -(\alpha_{k+1} + 1) < -2`$) and $`q_{k-1}`$ in the odd case ($`y = \alpha_{k+1} > 1`$) (`convergent_modInv_eq`, `convergent_cfSecondPoint_eq`), while conversely for $0 < s < c$ with $c \mid a s - 1$ and $\alpha \ne a/c$, $`y \notin [-2, 1]`$ characterizes convergent frames representing $\alpha$ (`exists_convergentFrame_iff_not_mem_Icc`). Moreover, when $`\alpha_{k+1} \ne 3`$, the next partial quotient $`A = \lfloor \alpha_{k+1} \rfloor`$ obeys the sharp dichotomy $`A \in \{1, 2\} \iff \rho(E) = 1`$ (`convergent_nextQuotient_eq_one_iff`) and $`A \ge 3 \iff \rho(E) < 1`$ (`convergent_nextQuotient_lt_one_iff`).
- **Diophantine Stabilization & Roth / `abc` Capacity Identifications:** For every nonempty finite set $`E \subset \mathbb{R}`$ of positive diameter $D = \max E - \min E > 0$ and every $N \ge 1$, both $`N \rho_1(N E)`$ and $`N \rho(N E)`$ lie in $`[4/D - 24/(N D^2),\, 4/D]`$ (`stabilization_rate_sandwich`), so $`\lim_{N \to \infty} N \rho_1(N E) = \lim_{N \to \infty} N \rho(N E) = 4 / \mathrm{diam}(E)`$ (`tendsto_scaled_slitConformalRadius`, `tendsto_scaled_integralConformalRadius`). Specializing yields $`4 c^2 \lvert \alpha - a/c \rvert`$ for the Roth pair (`rothPair_stabilizedCapacity_eq`) and — via convex-combination containment of $`-(v_a + v_b)/c`$ between $-v_a/a$ and $-v_b/b$ (`abcTriple_convex_and_diam_eq`) and global `divRadical` jet attainment (`integer_global_attainment`) — yields $`4\,\mathrm{rad}(a b c)/c`$ for every primitive positive triple $a + b = c$ (`abcMinimalWronskian_stabilizedCapacity_eq`, `exists_globalJet_abcStabilizedCapacity`).
- **Lean 4 Kernel Declarations:** `joukowskiMap_injOn`, `joukowskiMap_avoids_slit`, `joukowski_gronwall_le_and_eq`, `joukowski_interval_extremal`, `intSlitMap_avoids_imp_abs_sub_le`, `gronwall_coeff_eq_zero_of_one_lt`, `gronwall_rigidity_of_one_lt`, `gronwall_coeff_classification_at_one`, `intSlitMap_one_avoids_iff`, `intSlitMap_neg_one_hits_ne`, `intSlitMap_neg_one_not_avoids_two_points`, `admissibleSlit_iff_gronwall_of_one_le`, `admissibleIntegral_iff_gronwall_of_one_le`, `admissibleIntegralRadius_le_four_div_sub`, `slitConformalRadius_le_integralConformalRadius`, `twoPoint_conformalRadius_le_one_iff`, `cfPair_conformalRadius_le_one_iff`, `convergent_modInv_eq`, `convergent_cfSecondPoint_eq`, `exists_convergentFrame_iff_not_mem_Icc`, `convergent_nextQuotient_eq_one_iff`, `convergent_nextQuotient_lt_one_iff`, `stabilization_rate_sandwich`, `tendsto_scaled_slitConformalRadius`, `tendsto_scaled_integralConformalRadius`, `rothPair_stabilizedCapacity_eq`, `abcTriple_convex_and_diam_eq`, `abcMinimalWronskian_stabilizedCapacity_eq`, `exists_globalJet_abcStabilizedCapacity`
- **Executable CI Verification:** [`scripts/verify_integral_conformal_radius.py`](../scripts/verify_integral_conformal_radius.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Splitting the Dedekind compositum quotient

For number fields $A,B$ in an algebraic closure of the rationals, write $D=A\cap B$
and $L=AB$. The [compositum conjecture](../ArithmeticJets/DedekindCompositum.lean)
asks for an entire extension of the ratio

$$
R(A,B)=\frac{\zeta_L\zeta_D}{\zeta_A\zeta_B}
$$

from the half-plane $\Re(s)>1$. It suffices to check incomparable pairs where every
subfield of $A$ strictly above $D$ generates $L$ together with $B$, and likewise
with $A$ and $B$ exchanged. Existence for those pairs remains open.

Indeed, suppose there is a subfield $C$ of $A$ strictly above $D$ with $T=CB$ strictly
below $L$. Put $U=A\cap T$. Then $UB=T$, $U\cap B=D$ and $AT=L$, so

$$
R(A,B)=R(U,B)R(A,T).
$$

The intermediate zeta factors cancel in the half-plane of absolute convergence.
The product of the two entire extensions then gives the required witness everywhere.
Both new pairs have a smaller difference between the absolute degrees of their
compositum and intersection. Comparable pairs have ratio one. The argument allows
$U$ to be strictly larger than $C$, which matters in a nonmodular field lattice.

- The Lean proof uses `Cut`, `Ratio`, `combine`, `ratio_of_test` and `compositum_iff_test`.
- The [CI replay](../scripts/verify_achievements.py) checks all 584 ordered choices of a pair and a cut in the reversed subgroup lattice of $S_4$. In 24 cases $U$ strictly contains $C$.

---

## Number-Field Dedekind Ideal Frobenius Filtrations, Ideal von Mangoldt Terminal Jumps, and Prime-Ideal Dirichlet Series

In [`ArithmeticJets/DedekindFrobeniusFiltration.lean`](../ArithmeticJets/DedekindFrobeniusFiltration.lean), we extend the rational binomial-GCD Frobenius filtration (`FrobeniusFiltrationAndLifts.lean`) from $`\mathbb{Z}`$ to arbitrary algebraic number fields $`K`$ (`[Field K] [NumberField K]`, including non-PID Dedekind domains such as $`\mathbb{Z}[\sqrt{-5}]`$) and equate the resulting terminal-jump ideal Dirichlet series with the prime-ideal geometric series for real $`s > 1`$:

1. **Residue-Field Frobenius Vanishing, Multiplicity Filtration, and Scholze Period Jumps:**
   For every height-one prime ideal $`\mathfrak{p} \in \mathrm{HeightOneSpectrum}(\mathcal{O}_K)`$, $`N\mathfrak{p} \ge 2`$, $`x^{N\mathfrak{p}} - x \in \mathfrak{p}`$ for all $`x \in \mathcal{O}_K`$, and the Pólya–Frobenius product $`\prod_{r < k} (x^{(N\mathfrak{p})^{r+1}} - x)`$ lies in $`\mathfrak{p}^k`$. Defining $`G_d(\mathfrak{a}) := \prod_{\mathfrak{p} \mid \mathfrak{a}} \mathfrak{p}^{\max(0, v_{\mathfrak{p}}(\mathfrak{a}) - \lfloor\log_{N\mathfrak{p}} d\rfloor)}`$ for nonzero $`\mathfrak{a} \subseteq \mathcal{O}_K`$, $`G_0(\mathfrak{a}) = G_1(\mathfrak{a}) = \mathfrak{a}`$, $`G_{d_2}(\mathfrak{a}) \mid G_{d_1}(\mathfrak{a})`$ for $`d_1 \le d_2`$, $`G_{N\mathfrak{a}}(\mathfrak{a}) = \mathcal{O}_K`$, and across $`d = (N\mathfrak{p})^k - 1 \to (N\mathfrak{p})^k`$ ($`k \ge 1`$) the $`\mathfrak{p}`$-adic exponent drops by $`1`$ if and only if $`\mathfrak{p}^k \mid \mathfrak{a}`$.
2. **Exact Dedekind Ideal von Mangoldt Terminal Jump and Rational Compatibility:**
   For every nonzero ideal $`\mathfrak{a} \subseteq \mathcal{O}_K`$, $`G_{N\mathfrak{a} - 1}(\mathfrak{a}) = \mathfrak{p}`$ when $`\mathfrak{a} = \mathfrak{p}^k`$ ($`k \ge 1`$) and $`G_{N\mathfrak{a} - 1}(\mathfrak{a}) = \mathcal{O}_K`$ otherwise, yielding $`\log(N G_{N\mathfrak{a} - 1}(\mathfrak{a}) / N G_{N\mathfrak{a}}(\mathfrak{a})) = \Lambda_K(\mathfrak{a})`$ unconditionally. Over $`K = \mathbb{Q}`$, $`N G_d((n)) = n / \gcd(n, \mathrm{lcm}(1, \dots, d))`$ and $`\Lambda_{\mathbb{Q}}((n)) = \Lambda(n)`$ for all $`n \ge 1`$.
3. **Absolute Convergence, Finite-Cutoff Euler Derivatives, and Ideal-to-Prime Dirichlet Series Identity ($`s > 1`$):**
   Combining local geometric series (`local_euler_hasSum`) with `HasDerivAt` identities for individual Euler factors (`local_euler_hasDerivAt`) and finite bounded-norm Euler products (`finite_euler_log_hasDerivAt`), together with absolute convergence from `PrimeIdealWeights.lean` (`summable_prime_log_div`, `summable_ideal_terminal_jump`), `dedekind_frobenius_zeta_log_deriv` proves for all real $`s > 1`$ that $`\sum_{\mathfrak{a} \ne 0} (N\mathfrak{a})^{-s} \log(N G_{N\mathfrak{a} - 1}(\mathfrak{a}) / N G_{N\mathfrak{a}}(\mathfrak{a})) = \sum_{\mathfrak{p}} \frac{\log N\mathfrak{p}}{(N\mathfrak{p})^s - 1}`$. Derivatives are formalized here for individual Euler factors and finite bounded-norm Euler products; the classical analytic identification of either infinite series with $`-\zeta_K'(s)/\zeta_K(s)`$ is not formalized in this module.

- **Lean 4 Kernel Declarations:** `two_le_prime_absNorm`, `frobenius_sub_mem_prime`, `polya_frobenius_prod_mem_pow`, `idealVal`, `primeSupport`, `idealFrobeniusFiltration`, `idealFrobeniusFiltration_eq_finprod`, `idealFrobeniusFiltration_zero`, `idealFrobeniusFiltration_one`, `idealFrobeniusFiltration_dvd_of_le`, `idealFrobeniusFiltration_mono`, `absNorm_div_stripOne_eq_idealNormRadical`, `idealVal_filtration_step_prime_pow`, `idealFrobeniusFiltration_prime_pow_step`, `absNorm_filtration_step_of_unique_pow`, `idealFrobeniusFiltration_absNorm_self`, `idealVonMangoldt`, `prime_pow_eq_imp`, `log_idealFrobeniusFiltration_terminal_jump`, `rat_absNorm_idealFrobeniusFiltration_eq`, `rat_idealVonMangoldt_eq_vonMangoldt`, `local_euler_hasSum`, `local_euler_hasDerivAt`, `finite_euler_log_hasDerivAt`, `summable_prime_log_div`, `summable_ideal_terminal_jump`, `dedekind_frobenius_zeta_log_deriv`
- **Executable CI Verification:** [`scripts/verify_dedekind_frobenius_filtration.py`](../scripts/verify_dedekind_frobenius_filtration.py)

---

## Bogomolov–Miyaoka–Yau Section & Parshin–Zhang Reductions, Lang–Silverman Sublevel Monotonicity, and Effective Mordell Sharp Finiteness

In [BogomolovMiyaokaYauAndLangSilverman.lean](../ArithmeticJets/BogomolovMiyaokaYauAndLangSilverman.lean) and [EffectiveMordellSharpDeductions.lean](../ArithmeticJets/EffectiveMordellSharpDeductions.lean), the verbatim specification definitions of `BogomolovMiyaokaYau`, `LangSilvermanConjecture`, and `EffectiveMordellSharp` are preserved alongside unconditional structural reductions and Northcott qualitative finiteness deductions (leaving the underlying open Arakelov, Néron, and effective Diophantine conjectures themselves open):

- **Unconditional `GlobalSections` Characterization & Local-Chart Specialization (`BogomolovMiyaokaYau`):** Under `IsModel C f i`, pulling back base scalars $`c \in \mathcal{O}_E`$ along `(Scheme.ΓSpecIso (.of (𝓞 E))).inv ≫ f.appTop` (`pullbackSection`) commutes with `restrict C i U h` via `hModel.fibre.w` and `SmoothCurve.constants` (`restrict_pullbackSection`). Consequently, every local generator range `Set.range (fun a ↦ restrict C i U h a • power E m ϑ)` is already closed under $0$, $+$, and $`\mathcal{O}_E`$-scalar multiplication (`span_range_restrict_smul_power_eq`), proving Conjunct 2 of `SectionIdentities` unconditionally (`globalSections_mem_iff_forall_generator`, `sectionIdentities_iff_four`) and deducing the forward local-chart specialization of Conjunct 3 from Conjunct 1 and `hModel.nodes` (`exists_local_generator_of_mem_globalSections`, `sectionIdentities_iff_gluing`).
- **Sharp Parshin–Zhang Envelope & Zero-Loss 5-to-3 `BoundsWith` Reduction (`BogomolovMiyaokaYau`):** For $g \ge 1$, the piecewise Parshin–Zhang function `rho` satisfies $0 \le \rho(g, s)$ for $s \ge 0$ (`rho_nonneg_of_nonneg`) and $\rho(g, s) \le \min(2g - 2, 3s)$ for all $s \in \mathbb{R}$ (`rho_le_min`): on $3s \le g - 1$ ($\rho(g, s) = 3s$, covering $s \le 0$ without division), $3s \le 2g - 2$, while on $3s > g - 1$ ($3s > 0$), $`3s - (2g - 2 - (g - 1)^2/(3s)) = (3s - (g - 1))^2/(3s) \ge 0`$. Using `(1 : ℝ) / (m : ℝ) ≤ 1` for every $m \in \mathbb{N}$ (including $m = 0$) and infimum attainment in $\mathbb{N}_\infty$ whenever `nu C l ≠ ⊤` (`exists_model_card_node_le_nu_toNat`), $`0 \le \tau(C, l) \le \min(2g - 2, 3\nu(C, l)) \le 2g - 2`$ holds for $C.\mathrm{genus} \ge 1$, without assuming `NodeIdentities` (`tau_nonneg`, `tau_le_two_mul_genus_sub_two`, `tau_le_min_toNat`). For $g \ge 2$ and $\varepsilon \ge 0$, Conjuncts 1 (`{l | nu C l ≠ 0}.Finite`), 4, and 5 of `BoundsWith` imply Conjuncts 2 and 3 with zero constant loss (`finsum_tau_add_eps_le_one_add_eps_mul`, `finsum_scaled_tau_le_four_mul_genus_add_two`, `boundsWith_iff_three`, `computableBounds_iff_three`).
- **Zero-Loss 3-to-2 Internal Reduction of `LangSilvermanConjecture.OverGround`:** Endomorphism-orbit closures `module S` and generic-density generation `Generates S` are monotone in $S$ (`module_mono`, `generates_mono`), so `{P} ⊆ {Q | c.canon Q ≤ c.canon P}` discharges Conjunct 1 of `OverGround` unconditionally from Conjunct 2 (`over_of_sublevel_generates`, `overGround_iff_two`, `langSilvermanConjecture_statement_iff`).
- **Four-Clause Northcott Qualitative Finiteness from `EffectiveMordellSharp`:** Combining `NumberField.finite_setOfPred_logHeight₁_le` (`finite_of_absoluteLogHeight_le`), uniform coefficient height bounds (`exists_uniform_coeff_height_bound`), finite root fibers of degree $N \ge 1$ (`finite_nth_roots_fiber`), and unique first-nonzero-coordinate projective scaling `IsNormalizedProjRep` (`existsUnique_smul_normalizedProjRep`), every clause of `EffectiveMordellSharp.Statement` implies qualitative finiteness: `AllDegrees.Mordell` yields `{P : Fin 2 → K | MvPolynomial.eval P G = 0}.Finite` for `HasLargeHeight (MvPolynomial.map i G)` plane curves (`finite_plane_points_of_allDegrees_mordell`), `AllDegrees.Siegel` yields qualitative $S$-integral finiteness for $2g + n > 2$ (`finite_siegel_integral_points_of_allDegrees_siegel`), `CurveHeights.Superelliptic` yields `{p : F × F | p.1 ^ N = f.eval p.2}.Finite` (`finite_superelliptic_points_of_superelliptic`), and `CurveHeights.SmoothPlane` yields normalized projective finiteness on smooth plane curves of degree $N \ge 4$ (`finite_smoothPlane_proj_points_of_smoothPlane`, `effectiveMordellSharp_imp_qualitative_finiteness`).
- **Lean 4 Kernel Declarations:** `pullbackSection`, `restrict_pullbackSection`, `span_range_restrict_smul_power_eq`, `globalSections_mem_iff_forall_generator`, `exists_local_generator_of_mem_globalSections`, `sectionIdentities_iff_four`, `sectionIdentities_iff_gluing`, `rho_nonneg_of_nonneg`, `rho_le_min`, `tau_nonneg`, `tau_le_two_mul_genus_sub_two`, `tau_le_min_toNat`, `finsum_tau_add_eps_le_one_add_eps_mul`, `finsum_scaled_tau_le_four_mul_genus_add_two`, `boundsWith_iff_three`, `computableBounds_iff_three`, `module_mono`, `generates_mono`, `over_of_sublevel_generates`, `overGround_iff_two`, `langSilvermanConjecture_statement_iff`, `finite_of_absoluteLogHeight_le`, `finite_plane_points_of_allDegrees_mordell`, `finite_siegel_integral_points_of_allDegrees_siegel`, `finite_superelliptic_points_of_superelliptic`, `IsNormalizedProjRep`, `existsUnique_smul_normalizedProjRep`, `finite_smoothPlane_proj_points_of_smoothPlane`, `effectiveMordellSharp_imp_qualitative_finiteness`
- **Executable CI Verification:** [`scripts/verify_bmy_and_mordell_sharp.py`](../scripts/verify_bmy_and_mordell_sharp.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## No zeros on the right boundary of the critical strip

Suppose an entire function $Z$ agrees with $(s-1)\zeta_K(s)$ for $\Re(s)>1$.
Then $Z$ has no zero on $\Re(s)=1$. This reduces the zero condition in the
extended Riemann hypothesis to $0<\Re(s)<1$. The existence of such an extension
and the location of zeros inside the strip remain open here.

For $x>1$ and real $t$, the [local factor estimate](../ArithmeticJets/DedekindPhase.lean)
and the Euler product give

$$
1\le \left|\zeta_K(x)^3\zeta_K(x+it)^4\zeta_K(x+2it)\right|.
$$

Each term in the real logarithm of the local product is a nonnegative multiple
of $(1+\cos(n\theta))^2$. If $Z(1+it)=0$ for $t\ne0$, set $x=1+u$.
After clearing the shifts, the left side tends to $2|t|^5$ while the right side
contains $u$ times bounded factors, including the fourth power of the difference
quotient of $Z$ at $1+it$. This is impossible. At $t=0$ the residue is nonzero.

- **Lean 4 Kernel Declarations:** `phase_log_nonneg`, `norm_factor_bound`, `three_point_bound`, `shifted_bound`, `boundary_ne_zero`, `erh_open_strip_iff`, `erh_statement_iff`
- The [boundary proof](../ArithmeticJets/DedekindBoundary.lean) works over all number fields. The [CI replay](../scripts/verify_achievements.py) checks the squared local inequality at rational points of the unit circle.

---

## Zilber–Pink Effective-to-Qualitative and Combinatorial Habegger–Pila Reductions

In [ZilberPinkReductions.lean](../ArithmeticJets/ZilberPinkReductions.lean), exact unconditional reductions are proved on `ZilberPinkConjecture` (`PureShimura`, `OptimalSubvarieties`, `MixedShimura`, `PureShimuraBounds`, `MixedShimuraBounds`, and `Statement`), while leaving the geometric well-definedness clauses and the effective Ackermann bounds themselves open:

- **Effective-to-Qualitative Pure & Mixed Shimura `OptFinite` Deductions:** For every pure Shimura datum $(L, J_0, \Gamma)$ satisfying `PureShimura.Arithmetic`, `PureShimuraBounds.exists_small_and_index` constructs an explicit finite bound $`s = n + \lvert T\rvert + \sum_{i,j,k}\lvert c_{ijk}\rvert`$ proving `Small L s ∧ Index L J₀ Γ s`, so `PureShimuraBounds.effectiveBound_imp_optFinite` deduces finiteness of `{W | Optimal L J₀ Γ V W}` for every subvariety $V$ from `PureShimuraBounds.EffectiveBound`. For every mixed Shimura datum $(D, \mu_0, \Gamma)$ satisfying `MixedShimura.Arithmetic`, `MixedShimuraBounds.exists_small_and_index` combines Noetherian finite generation of $`D.u \le \mathbb{Q}^n`$ with explicit rational numerator/denominator sums `vecHeight` on $D.w$ and the generators of $D.u$ to prove `MixedShimuraBounds.Small D s ∧ Index D μ₀ Γ s`, deducing `OptimalSubvarieties.OptFinite` from `MixedShimuraBounds.EffectiveBound`.
- **Combinatorial Habegger–Pila `OptFinite → AtypFinite` Theorem (`OptimalSubvarieties.optFinite_imp_atypFinite`, `PureShimura.optFinite_imp_atypFinite`, `zilberPink_statement_iff`):** From the existing `WellDefined` chain and special-hull clauses (`∀ S, SpecialSet S → Subvariety S`, `IsGreatest (chains X) N`, and `∀ W, Subvariety W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S`) alone, `krullDim_strictMono` appends $Z$ to a maximal chain in $Y$ to prove that $`Y \subset Z`$ implies $`\dim Y + 1 \le \dim Z`$. Given any atypical component $W$ in $(S, V)$, `exists_optimal_superset` enlarges $W$ to a maximal-dimension subvariety $`Q \subseteq V`$ with `defect Q ≤ defect W < dim S - dim V`, and proves $Q$ is both `Optimal` in $V$ and `Atypical` in $(S, V)$ via its special hull $`\langle Q\rangle`$. Consequently, `OptFinite → AtypFinite` holds unconditionally in both `OptimalSubvarieties` and `PureShimura`, and `zilberPink_statement_iff` eliminates all four qualitative finiteness conjuncts from `ZilberPinkConjecture.Statement`.
- **Lean 4 Kernel Declarations:** `PureShimuraBounds.exists_small_and_index`, `PureShimuraBounds.effectiveBound_imp_optFinite`, `MixedShimuraBounds.vecHeight`, `MixedShimuraBounds.exists_small_and_index`, `MixedShimuraBounds.effectiveBound_imp_optFinite`, `HabeggerPila.krullDim_strictMono`, `HabeggerPila.exists_optimal_superset`, `HabeggerPila.optFinite_imp_atypFinite`, `OptimalSubvarieties.optFinite_imp_atypFinite`, `OptimalSubvarieties.zilberPinkHolds_iff_optFinite`, `PureShimura.optFinite_imp_atypFinite`, `PureWellDefinedAll`, `MixedWellDefinedAll`, `zilberPink_statement_iff`
- **Executable CI Verification:** [`scripts/verify_zilber_pink.py`](../scripts/verify_zilber_pink.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Zero multiplicities in Dedekind quotients

Suppose each field in an equation has an entire function $Z_F$ agreeing with
$(s-1)\zeta_F(s)$ for $\Re(s)>1$. Write $m_F(s)$ for the order of its zero at
$s$, with order zero at a nonzero value. The [division criterion](../ArithmeticJets/DedekindOrders.lean)
gives the following equivalences.

- The quotient equation for $K/k$ has an entire solution exactly when $m_k(s)\le m_K(s)$ for every $\Re(s)<1$.
- For $L=KM$ and $k=K\cap M$, the compositum equation has an entire solution exactly when $m_K(s)+m_M(s)\le m_L(s)+m_k(s)$ for every $\Re(s)<1$.

The identity theorem extends the regularized product equation to the plane.
Conversely, the inequalities rule out every pole of the meromorphic ratio.
Its analytic extension supplies the witness, including at common zeros where
pointwise division can give the wrong value. Nonvanishing on $\Re(s)\ge 1$
removes that region from both tests.

For the full conjecture, Lean proves an equivalence with no extra assumptions.
The two original clauses together are equivalent to existence of all the
regularizations and the two families of order inequalities above. Indeed, the
quotient clause over $\mathbb Q$ supplies an entire factor for every field.
Multiplying it by the regularized Riemann zeta function constructs $Z_F$.
Proving the conditions on the right remains open in this development.

- **Lean 4 Kernel Declarations:** `regularized_division_iff`, `zero_left`, `quotient_orders_iff`, `compositum_orders_iff`, `statement_iff_orders`
- The [CI replay](../scripts/verify_achievements.py) compares order sums with exact polynomial division for products with two possible roots and repeated factors.

---

## 6. All $a \ge 1$ Ideal-LCM Equivalences of ERH, $0.71\%$ Critical-Line Phase Alignment, & 3-Sample Decoder

- **Context & Problem Solved:** Corollary 4.5 of `Jet-spectra.tex` proved an LCM criterion for the Riemann Hypothesis only under the heavy restriction $a \ge 16$. By analyzing the exact remainder signs $`(x + c_0)t^{-2} \ge 0`$ and $-(1 - t^{-2})\log(1 - t^{-2}) \ge 0$ and machine-verifying finite base cases in Lean 4, we eliminate $a \ge 16$ completely down to **every integer $a \ge 1$** (including $a = 1$), extend the equivalence to Dedekind ideal LCMs $`\mathfrak{L}_K(j)`$ for $`\mathrm{ERH}(\zeta_K)`$, upgrade the unconditional positive oscillation at $t = 7$ to $+0.04238522 > +0.0412$, and discover the $0.71\%$ coherent phase alignment of all critical-line zeros at $x = 0$.
- **Mathematical Statement:**
  1. **All $a \ge 1$, All $k \ge 1$ Clean & Shifted Equivalences:** For any fixed integer $a \ge 1$, RH holds if and only if $`\sum_{j=1}^{k^a - 1}(2j+1)\log\mathrm{lcm}(1,\ldots,j) > \frac{2}{3}k^{3a} - k^{5a/2}`$ for all $k \ge 1$ (and equivalently $`> \frac{2}{3}k^{3a} - \log(2\pi)k^{2a} - c_{\mathrm{RH}} k^{5a/2}`$ for all $k \ge 1$, where $`c_{\mathrm{RH}} = 2(2 + \gamma_{\mathrm{E}} - \log 4\pi) \approx 0.09238284`$). Globally over any number field $K$, $`\mathrm{ERH}(\zeta_K) \iff \sum_{j=1}^{k^a - 1}(2j+1)\log N\mathfrak{L}_K(j) \ge \frac{2}{3}k^{3a} - C_K k^{5a/2}`$ for all $k \ge 2$.
  2. **Coherent Critical-Line Phase Alignment at $x = 0$ & Positive Oscillation at $t = 7$:** Every critical-line conjugate pair $\rho = \frac{1}{2} \pm i\gamma$ with $\gamma^2 > \frac{5}{4}$ (satisfied by every nontrivial Riemann zero since $`\gamma_1 \approx 14.1347 > \frac{\sqrt{5}}{2}`$) satisfies

     ```math
     \mathrm{Re}\!\left(\frac{2}{\rho(\rho + 2)} + \frac{2}{\bar{\rho}(\bar{\rho} + 2)}\right) = \frac{4(5/4 - \gamma^2)}{(1/4 + \gamma^2)(25/4 + \gamma^2)} < 0,
     ```

     aligning with identical negative sign to drive $`\lvert W(0)\rvert = \frac{5}{6} - \gamma_{\mathrm{E}} + \frac{\zeta'(3)}{\zeta(3)} \approx 0.09129499`$ within $0.71\%$ of $`c_{\mathrm{exact}} \approx 0.0919471`$, while $`R_2(7) = 78\log 2 + 40\log 3 + 24\log 5`$ gives $W(\log 7) \approx +0.04238522 > +0.0412$.
  3. **Three-Sample Divided-Slope Decoder:** $`\mathcal{D}_q Y = \frac{Y(q+1) - Y(q)}{2q+1} - \frac{Y(q) - Y(q-1)}{2q-1}`$ annihilates $A t^2 + B$ identically, isolates $`\mathbf{1}_{u = q}`$ on $`(t^2 - u^2)_+`$, and has $\ell^1$ noise amplification $\frac{8q}{4q^2 - 1}$, stably recovering integer prime-power weights when input errors are $< \frac{4q^2 - 1}{16q}$.
- **Proof Idea:** Quadratic summation by parts transforms $`\sum_{j=1}^{t-1}(2j+1)\psi_K(j)`$ into $`\sum_{u=1}^{t-1}(t^2 - u^2)\Lambda_K(u)`$; Lean 4 directly verifies base cases $1 \le k \le 8$ (`lcm_rh_base_cases`, `lcm_rh_cubic_cases_five_to_eight`), exact $t = 7$ (`weighted_log_lcm_seven`), and the complex conjugate-pair real-part identity (`critical_line_pair_neg_at_zero`).
- **Lean 4 Kernel Declarations:** `critical_line_pair_neg_at_zero`, `lcm_rh_cubic_cases_five_to_eight`, `lcm_rh_cubic_cases_one_to_eight`, `power_weighted_sum`, `square_weighted_sum`, `weighted_log_lcm`, `lcm_rh_base_cases`, `weighted_log_lcm_seven`, `squareJump_ramp`, `squareJump_affine`, `squareJump_l1_norm`, `three_error`, `three_layer_stable_recovery`
- **Executable CI Verification:** `verify_achievement_6_lcm_erh_and_decoder` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §6, Theorems 6.1(b) and 6.3

---

## Multi-Point Vandermonde Evaluation Indices, Binomial Superfactorial Determinants, and Jacobi Bialternants

- **Module:** [`ArithmeticJets/MultiPointVandermondeJets.lean`](../ArithmeticJets/MultiPointVandermondeJets.lean) (`57` `sorry`-free propositions: `46` theorems and `11` lemmas).
- **What Is Proved:**
  1. **Exact $n$-Point Monomial Subring Index:** For any pairwise-distinct tuple $`x : \mathrm{Fin}\ n \to \mathbb{Z}`$ (`Function.Injective x`), the Newton evaluation vectors $`k \mapsto \prod_{i < j} (x_k - x_i)`$ form a lower-triangular free $\mathbb{Z}$-basis of `Subring.closure {x}`, proving the exact sublattice index $`[\mathbb{Z}^n : \mathbb{Z}[x]] = \prod_{i < k} |x_k - x_i| = |\det V(x)|`$ via a self-contained inductive lower-triangular index bijection (`lowerTriangular_vecSpanSubgroup_index`, `subring_closure_toAddSubgroup_eq_newtonSpan`, `monomialSubring_index_eq_vandermonde`, `monomialSubring_index_eq_natAbs_det_vandermonde`).
  2. **Binomial Vandermonde Determinant, Superfactorial Divisibility, and $`\mathrm{Int}_{n-1}(\mathbb{Z})`$ Evaluation Index:** For every tuple $`x : \mathrm{Fin}\ n \to \mathbb{Z}`$, $`\det_{k, j < n}(\binom{x_k}{j}) \cdot \prod_{j < n} j! = \det V(x)`$ (`binomVandermonde_det_mul_superfactorial`, `binomVandermonde_transpose_det_mul_superfactorial`), yielding universal superfactorial divisibility $`(\prod_{j < n} j!) \mid \det V(x)`$ (`superfactorial_dvd_vandermonde_det`). Together with Pólya's binomial basis characterization of $`\mathrm{Int}_{m-1}(\mathbb{Z})`$ (`isIntValuedPoly_iff_mem_binom_span`), this proves for injective $`x : \mathrm{Fin}\ n \to \mathbb{Z}`$ the exact relative index $`[\mathrm{ev}_x(\mathrm{Int}_{n-1}(\mathbb{Z})) : \mathbb{Z}[x]] = \prod_{j < n} j!`$ (`monomial_relIndex_intValuedEvalSubgroup`), the absolute index $`[\mathbb{Z}^n : \mathrm{ev}_x(\mathrm{Int}_{n-1}(\mathbb{Z}))] = (\prod_{i < k} |x_k - x_i|) / (\prod_{j < n} j!)`$ (`intValuedEvalSubgroup_index`), and for $n \ge 1$ the consecutive-interval surjectivity characterization $`\mathrm{ev}_x(\mathrm{Int}_{n-1}(\mathbb{Z})) = \mathbb{Z}^n \iff \exists a \in \mathbb{Z},\ \mathrm{range}(x) = [a, a + n) \cap \mathbb{Z}`$ (`intValuedEvalSubgroup_eq_top_iff_consecutive`).
  3. **Multi-Point Wronskian, Jacobi Bialternant Identity, and $`\mathrm{Int}_d(\mathbb{Z})`$ Wronskian GCD Bounds:** Replacing the top column of $V(x)$ ($`x : \mathrm{Fin}\ (n + 1) \to \mathbb{Z}`$) by $`i \mapsto f(x_i)`$ annihilates all polynomials of degree $< n$ (`multiWronskian_vanish_of_lt`, `multiWronskian_poly_eq_zero_of_degree_lt`), satisfies Jacobi's bialternant identity $`W_{n+1}(x; t \mapsto t^j) = \det V(x) \cdot h_{j-n}(x)`$ for all $j \ge n$ (`multiWronskian_jacobi_bialternant`), specializes at $n = 2$, $x = (0, a, c)$ to $(c - a) f(0) - W(f; a, c)$ (`multiWronskian_threePoint_eq`, `multiWronskian_threePoint_of_map_zero`), and satisfies the universal $`\mathrm{Int}_d(\mathbb{Z})`$ GCD divisibility lower bounds $`|\det V(x)| / \gcd(|\det V(x)|, \mathrm{lcm}_{n \le j \le d} j!) \mid \mathrm{multiWronskianGcd}(x, d)`$ and $`|\det V(x)| / \gcd(|\det V(x)|, (\prod_{r < n} r!) \cdot \mathrm{lcm}_{n \le j \le d} j!) \mid \mathrm{binomMultiWronskianGcd}(x, d)`$ (`vandermonde_div_gcd_dvd_multiWronskianGcd`, `vandermonde_div_superfac_gcd_dvd_binomMultiWronskianGcd`).
- **Lean 4 Kernel Declarations:** `lowerTriangular_vecSpanSubgroup_index`, `subring_closure_toAddSubgroup_eq_newtonSpan`, `monomialSubring_index_eq_vandermonde`, `monomialSubring_index_eq_natAbs_det_vandermonde`, `binomVandermonde_det_mul_superfactorial`, `superfactorial_dvd_vandermonde_det`, `isIntValuedPoly_iff_mem_binom_span`, `monomial_relIndex_intValuedEvalSubgroup`, `intValuedEvalSubgroup_index`, `intValuedEvalSubgroup_eq_top_iff_consecutive`, `multiWronskian_vanish_of_lt`, `multiWronskian_jacobi_bialternant`, `multiWronskian_threePoint_eq`, `multiWronskian_eq_superfactorial_mul_binomMultiWronskian`, `vandermonde_div_gcd_dvd_multiWronskianGcd`, `vandermonde_div_superfac_gcd_dvd_binomMultiWronskianGcd`
- **Executable CI Verification:** [`scripts/verify_multipoint_vandermonde_jets.py`](../scripts/verify_multipoint_vandermonde_jets.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py))

---

## Shifted-Progression $p$-Adic Polynomial Interpolation, Trace Moduli, and Exponential Growth

- **Module:** [`ArithmeticJets/ShiftedProgressionTrace.lean`](../ArithmeticJets/ShiftedProgressionTrace.lean) (`35` `sorry`-free propositions: `31` theorems and `4` lemmas).
- **What Is Proved:**
  1. **Shifted-Progression Trace Moduli and Rescaled Binomial $p$-Integrality:** Defines $`C_{s, j} = \prod_{p \le j} p^{v_p(\lfloor j / p^s \rfloor !)}`$ (`traceModulus`), proves the Legendre split $`v_p(C_{s, j}) + \sum_{k = 1}^s \lfloor j / p^k \rfloor = v_p(j!)`$ (`traceModulus_factorization_add_prefix`, `traceModulus_factorization_eq_sum_gt`), proves coefficientwise divisibility of $`\prod_{i < j} ((b - i) + p^s Y)`$ by $`p^{\sum_{k = 1}^s \lfloor j / p^k \rfloor}`$ (`rescaledFallingPoly_coeff_dvd`), and deduces that $`C_{s, j} \binom{b + p^s Y}{j} \in \mathbb{Q}[Y]`$ has $p$-integral coefficients (`traceModulus_mul_rescaledBinomPoly_isPIntegral`).
  2. **Exact $p$-Integral Progression Interpolation Equivalence (`Jet-extensions` §3.3 (2) ↔ (3)):** Proves `shifted_progression_interp_iff_traceModulus_dvd`: for any sequence $f : \mathbb{N} \to \mathbb{Z}$ and $s \ge 1$, every shifted residue progression $n \mapsto f(b + p^s n)$ ($p$ prime, $0 \le b < p^s$) admits finite-prefix interpolation by $p$-integral polynomials in $\mathbb{Q}[Y]$ if and only if $`C_{s, j} \mid \Delta^j f(0)`$ for all $j \ge 0$.
  3. **Strict Separation Witness and Exponential Growth Rate:** For `sepWitness x = 4 * Nat.choose x 8`, proves $`f(x + p^2) \equiv f(x)\ (\mathrm{mod}\ p)`$ for every prime $p$ (`sepWitness_congr_prime_sq`), yet $`C_{1, 8} = 8 \nmid 4 = \Delta^8 f(0)`$ (`traceModulus_one_eight`, `sepWitness_fwdDiffIter_eight`, `not_traceModulus_one_eight_dvd`) and no $2$-integral polynomial interpolates $n \mapsto f(2n)$ on $\{0, 1, 2, 3, 4\}$ (`not_exists_twoIntegral_interp_sepWitness`). Proves summability and dominated-convergence convergence $`\lim_{j \to \infty} (\log C_{s, j}) / j = \sum_p \log p / (p^s (p - 1)) > 0`$ for every $s \ge 1$ (`summable_traceGrowth_term`, `tendsto_log_traceModulus_div`, `traceGrowth_limit_pos`).
- **Lean 4 Kernel Declarations:** `traceModulus_factorization`, `traceModulus_factorization_eq_sum_gt`, `traceModulus_factorization_add_prefix`, `rescaledFallingPoly_coeff_dvd`, `traceModulus_mul_rescaledBinomPoly_isPIntegral`, `newton_expansion`, `shifted_progression_interp_iff_traceModulus_dvd`, `traceModulus_one_eight`, `sepWitness_fwdDiffIter_eight`, `not_traceModulus_one_eight_dvd`, `sepWitness_congr_prime_sq`, `not_exists_twoIntegral_interp_sepWitness`, `summable_traceGrowth_term`, `tendsto_log_traceModulus_div`, `traceGrowth_limit_pos`
- **Executable CI Verification:** [`scripts/verify_shifted_progression_trace.py`](../scripts/verify_shifted_progression_trace.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py))

---

## Rational marks from the divisor estimate

The [marked-height implication](../ArithmeticJets/SharpMordell/MarkHeight.lean)
proves that the ring estimate for divisors implies the estimate for rational
marks at the same genus, degree, field bound, error and additive constant.
Thus the original ring conjunction reduces to the point estimate at depth 22
and the divisor estimate at depth 23. Both quantitative bounds remain open.

---

## Continuous-Frobenius Rational-Orbit No-Go Theorems and Perfect Monoid-Algebra Infinitesimal Collapse

- **Module:** [`ArithmeticJets/ContinuousFrobeniusNoGo.lean`](../ArithmeticJets/ContinuousFrobeniusNoGo.lean) (`38` `sorry`-free propositions: `37` theorems and `1` lemma).
- **What Is Proved:**
  1. **Prime-Power Root, Polynomial Composition, and Uniformizer Leading-Order No-Go:** For every prime $p$, $a^m = p \iff a = p \land m = 1$ (`pow_eq_prime_iff`, `not_exists_pow_eq_prime_of_two_le`). Over any integral domain (in particular $`\mathbb{F}_p = \mathrm{ZMod}\ p`$), $n$-fold polynomial composition satisfies `natDegree (polyCompIter f n) = f.natDegree ^ n` (`polyCompIter_natDegree_eq_pow`), ruling out `polyCompIter f n = X ^ p` for all $n \ge 2$ (`not_exists_polyCompIter_eq_X_pow_prime`, `not_exists_polyCompIter_eq_X_pow_prime_domain`). Origin-fixing polynomials admitting unit-leading uniformizer data $(a, u)$ ($a \ge 1$, $u \in R^\times$) compose via $`(a_1, u_1) \cdot (a_2, u_2) = (a_1 a_2, u_1 u_2^{a_1})`$ (`HasUniformizerLead.comp`, `HasUniformizerLead.iter`), ruling out `polyCompIter f n = X ^ p` among polynomials admitting such unit-leading uniformizer data over any nontrivial commutative ring $R$ for $n \ge 2$ (`not_exists_hasUniformizerLead_iter_eq_X_pow_prime`).
  2. **Abstract Pointed-Orbit Period Theorem (`Frobenius-legs` §2 Theorem 2.1):** `PointedCurveEndoModel S p` packages an abstract pointed set $(S, P)$ with a self-map $\mathrm{frob} : S \to S$ fixing $P$ (no geometric curve, Frobenius morphism, or local uniformizer is constructed). Given `RootFrobeniusWitness M ψ n` — i.e., a map $\psi : S \to S$ with $\psi^{[n]} = \mathrm{frob}$ equipped with a hypothesized fixed-point order function `localOrder` on fixing iterates $\psi^{[k]}(P) = P$ satisfying $1 \le \mathrm{localOrder}(h)$, multiplicativity $\mathrm{localOrder}(h_{mk}) = \mathrm{localOrder}(h_k)^m$, and the order $p$ clause $\mathrm{localOrder}(h_n) = p$ (`localOrder_frob`) — assuming `p.Prime` forces exact minimal period $n$ at $P$ ($\psi^{[d]}(P) \ne P$ for all $1 \le d < n$, `orbit_minimal_period_eq`) and an injective orbit of cardinality $n$ (`orbit_fin_injective`, `orbit_image_card_eq`). Under `p.Prime` on a finite set $S$, this forces $n \le |S|$ (`root_degree_le_card`) and rules out `RootFrobeniusWitness` for all $n > |S|$ (`not_exists_rootFrobeniusWitness_of_card_lt`).
  3. **Divisible Monoid-Algebra Perfection and Infinitesimal Neighborhood Collapse:** For any prime $p$ and additive commutative monoid $M$, Frobenius on `AddMonoidAlgebra (ZMod p) M` is surjective when $M$ is $p$-divisible (`addMonoidAlgebra_frobenius_surjective`) and bijective when $m \mapsto p \cdot m$ is bijective (`addMonoidAlgebra_frobenius_bijective`), instantiated for $`\mathbb{R}_{\ge 0}`$ (`frobenius_nnreal_monoidAlgebra_bijective`) and $`\mathbb{Q}_{\ge 0}`$ (`frobenius_nnrat_monoidAlgebra_bijective`). In every characteristic $p$ commutative ring with surjective Frobenius, every radical ideal $I$ satisfies $I^2 = I$ and $I^k = I$ for all $k \ge 1$, with $`\inf_{k \ge 1} I^k = I`$ (`radical_ideal_sq_eq_self`, `radical_ideal_pow_eq_self`, `radical_ideal_iInf_pow_eq_self`, `nnreal_monoidAlgebra_radical_ideal_pow_eq_self`, `nnrat_monoidAlgebra_radical_ideal_pow_eq_self`), contrasted with $(X)$ in $`\mathbb{F}_p[X]`$ where $(X)$ is radical yet $(X)^2 \ne (X)$ (`polynomial_span_X_isRadical_and_sq_ne`).
- **Lean 4 Kernel Declarations:** `pow_eq_prime_iff`, `not_exists_pow_eq_prime_of_two_le`, `polyCompIter_natDegree_eq_pow`, `not_exists_polyCompIter_eq_X_pow_prime`, `HasUniformizerLead.comp`, `HasUniformizerLead.iter`, `not_exists_hasUniformizerLead_iter_eq_X_pow_prime`, `orbit_minimal_period_eq`, `orbit_fin_injective`, `orbit_image_card_eq`, `root_degree_le_card`, `not_exists_rootFrobeniusWitness_of_card_lt`, `addMonoidAlgebra_frobenius_surjective`, `addMonoidAlgebra_frobenius_bijective`, `frobenius_nnreal_monoidAlgebra_bijective`, `frobenius_nnrat_monoidAlgebra_bijective`, `radical_ideal_sq_eq_self`, `radical_ideal_pow_eq_self`, `nnreal_monoidAlgebra_radical_ideal_pow_eq_self`, `nnrat_monoidAlgebra_radical_ideal_pow_eq_self`, `polynomial_span_X_isRadical_and_sq_ne`
- **Executable CI Verification:** [`scripts/verify_continuous_frobenius_nogo.py`](../scripts/verify_continuous_frobenius_nogo.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py))

---

## Optimal Site-Insertion Order, `(2 / 3) ^ (1 / k)` Profile Optimum, and Value-Lattice Box Sandwich

- **Module:** [`ArithmeticJets/SiteInsertionOrder.lean`](../ArithmeticJets/SiteInsertionOrder.lean) (`23` `sorry`-free propositions: `21` theorems and `2` lemmas).
- **What Is Proved:**
  1. **Ultrametric Step Divisibility & Permutation-Invariant Total Insertion Product (`Jet-extensions` eq. (996)):** For `stepModulus k h = ∏ p ∈ h.primeFactors, p ^ (h.factorization p + 1 - k)` (`stepModulus_pos`, `stepModulus_factorization`), for $k \ge 2$, any three distinct integers satisfy the ultrametric compatibility `Nat.gcd (stepModulus k |x - y|) (stepModulus k |x - z|) ∣ stepModulus k |y - z|` (`gcd_stepModulus_dvd`). For every bijection `σ : Fin (N + 1) ≃ Fin (N + 1)` and `k ≥ 2`, the product of sequential insertion LCM moduli `siteInsertMod k σ i` (`siteInsertMod_pos`) is independent of `σ` and equals `totalInsertMod k N` (`totalInsertMod_pos`, `prod_siteInsertMod_eq_totalInsertMod`).
  2. **Two-Outer-Thirds Interval-Covering Lemma & Exact `(2 / 3) ^ β` Profile Optimization (`Jet-extensions` §4.1):** Whenever `0 < A` and `3 * A ≤ 2 * B`, consecutive quotient intervals `[A / (j + 1), B / (j + 1)]` and `[A / j, B / j]` (`j ≥ 2`) overlap (`interval_quotient_overlap`) and cover `(0, B / 2]` (`interval_quotient_cover`). For all `0 < β < 1`, the ends-inward profile `endsInwardProfile β` is strictly increasing on `[0, 1/3]` (`endsInwardProfile_strictMonoOn`), strictly decreasing on `[1/3, 1/2]` (`endsInwardProfile_strictAntiOn`), and attains its global maximum `(2 / 3) ^ β` at `1 / 3` (`endsInwardProfile_at_third`, `endsInwardProfile_le_max`); the matching lower profile `outerThirdsLower β` is strictly decreasing on `[0, 1/3]` (`outerThirdsLower_strictAntiOn`) and attains its global minimum `(2 / 3) ^ β` at `1 / 3` (`outerThirdsLower_at_third`, `outerThirdsLower_ge_min`).
  3. **Value-Lattice Box-Counting Sandwich & Sub-Critical Entropy Identity (`Jet-extensions` §4.3):** For `boundedStepJets k N H` (`zero_mem_boundedStepJets`), sequential fiber counting (`card_residue_class_in_Icc`) yields `(boundedStepJets k N H).card ≤ ∏_{i > 0} (2 * H / siteInsertMod k σ i + 1)` for every bijection `σ` with `σ 0 = 0` (`boundedStepJets_card_le`) and its logarithmic form `log_boundedStepJets_card_le`; pairwise-compatible finite-system Chinese Remainder Theorem (`exists_int_congr_finset_of_gcd_dvd`) + value-lattice coset pigeonhole yield `(H + 1) ^ N ≤ (boundedStepJets k N H).card * ∏_{i > 0} siteInsertMod k σ i` for `k ≥ 2` and `σ 0 = 0` (`boundedStepJets_card_lower`) and its logarithmic form `log_boundedStepJets_card_lower`, paired with the exact sub-critical entropy slack identity `subcritical_slack_identity`.
- **Lean 4 Kernel Declarations:** `stepModulus_factorization`, `gcd_stepModulus_dvd`, `prod_siteInsertMod_eq_totalInsertMod`, `interval_quotient_overlap`, `interval_quotient_cover`, `endsInwardProfile_strictMonoOn`, `endsInwardProfile_strictAntiOn`, `endsInwardProfile_le_max`, `outerThirdsLower_strictAntiOn`, `outerThirdsLower_ge_min`, `boundedStepJets_card_le`, `log_boundedStepJets_card_le`, `exists_int_congr_finset_of_gcd_dvd`, `boundedStepJets_card_lower`, `log_boundedStepJets_card_lower`, `subcritical_slack_identity`
- **Executable CI Verification:** [`scripts/verify_site_insertion_order.py`](../scripts/verify_site_insertion_order.py) (invoked from [`scripts/verify_achievements.py`](../scripts/verify_achievements.py))

For $n$ distinct marks, take the intersection of their evaluation kernels.
The finite gap condition supplies a function with a pole. Subtract each marked
value and multiply the resulting nonzero factors to obtain a nonzero member of
the ideal. The ideal is radical, and interpolation identifies its quotient
with the product of $n$ copies of the ground field. At a good place the
separating differences have absolute value one, so the same interpolation
works over the integral ring and proves finiteness and formal unramifiedness.
The empty family gives the unit ideal and a zero-dimensional quotient.

Finally, a list of distinct characters as long as the quotient dimension
exhausts all characters into the extension field. The divisor witnesses
therefore control every rational mark without changing the Laurent expansions
or the exceptional set.

- **Lean 4 Kernel Declarations:** `split_quotient`, `mark_ideal_ne_bot`, `character_exhaustion`, `divisor_reduction_of_marked`, `marked_height_of_divisor`, `pair_height_iff_divisor`, `rings_iff_point_and_divisor`
- The numerical checks interpolate over prime-power residue rings and test a collision modulo the residue characteristic.

---

## Sharp Mordell via disc heights

[The strengthened reduction](../ArithmeticJets/SharpMordell/Canonical.lean) proves that the full
[Sharp Mordell statement](../ArithmeticJets/SharpMordell/Defs.lean) is equivalent
to the conjunction of two groups of open inputs.

- **Geometry** requires a finite cover by Weil families,
  finiteness of bad primes, a psi height for the four-pointed line and both
  directions of comparison between discs and Weil heights.
- **Four groups of estimates** remain. These are the height and divisor
  Ackermann bounds and the point and pair inequalities over rings.

The [degree-zero pair argument](../ArithmeticJets/SharpMordell/PairedBounds.lean)
removes two unmarked estimates from the height Ackermann bounds. For any
genus, degree budget, error and additive constant, the degree-zero pair
estimate is equivalent to the disc estimate. The zero-pole estimate is
equivalent to the pluriform estimate with both coefficients equal to
$1+\varepsilon$.

To keep the same set of bad primes, extend the distinguished point to a
section of the proper model by the valuative criterion. The section is a
closed immersion, its composite with the structure map is the identity,
and its generic fibre consists of exactly the distinguished point.
An empty divisor has unit ideal, so its quotient has dimension zero.
Finite linear combinations of disc witnesses then have no character
conditions. For polar forms, the constant one clears poles on empty
support, and exponent zero suffices in the reverse direction.

Specializing at degree zero preserves $g \le s$, the extension degree,
and the two additive terms $A(19,s+5)$ and $A(19,s+5)+4s$, where $A$
is the Ackermann function. The line, pair and pole bounds still need proofs.

- **Lean 4 Kernel Declarations:** `section_reduction`, `empty_good_iff`, `divisor_height_top_iff`, `polar_forms_empty_iff`, `pair_zero_iff`, `pole_zero_iff`, `height_bounds_iff_paired`, `statement_iff_paired`
- The finite checks reduce primitive projective coordinates modulo prime powers and compare the affine bound coefficients using exact fractions.

The canonical estimate follows from the divisor estimate over the **given**
extension. Every closed mark contributes a positive residue degree. When the
number of marks equals their total degree, every residue degree is one.
Inverting the residue field isomorphism gives a rational section through
each mark. Its pullback has a single centre over that mark because the
spectrum of the extension field has just one point. Enumerating those
centres produces the required splitting, including for empty support.

This construction preserves the chosen point, base change, exceptional set,
mass condition and every numerical constant. It proves an implication for
arbitrary divisor bounds. It does not supply the divisor bound itself or a
splitting for general nonrational support.

- **Lean 4 Kernel Declarations:** `card_eq_degree_iff`, `section_of_degree_one`, `section_fiber`, `split_rational_support`, `canonical_of_divisor_forms`, `canonical_of_divisor`, `statement_iff_four_estimates`
- The finite-field tests enumerate supports over three quadratic extensions, including the empty support and the two roots of a nonsplit quadratic.

For a presentation of height $w$, the comparisons give a lower bound $w-a$
for every admissible disc bound and a witness $w+b$. This proves the infimum
is a greatest lower bound without requiring it to be attained. A finite cover
makes differences of psi heights uniformly bounded for fixed genus and degree.
A splitting witness recovers the degree whenever a height is presented.

The diagonal disc bound follows from finiteness of the bad set and the height
Ackermann bounds. For the polynomial part, a standard smooth chart is étale
over the affine line. Its local rings are integrally closed because their maximal
ideals are extended from principal ideals. Thus when a nonconstant monic $f$
vanishes at a mark after evaluation at $u$, the parameter $u$ is regular there.
The product of the minimal polynomials of its residues is divisible by $f$.
Consequently $\deg f$ is at most the sum of the residue degrees, as required
to apply the line estimate. The constant case has degree zero. The other part
uses the pair estimate on precisely the bad primes.

The [splitting degree theorem](../ArithmeticJets/SharpMordell/SplitDegree.lean)
settles the size of **every** supplied splitting in characteristic zero.
After passing to an algebraic closure of the splitting field, count the points
above the marked support in two ways. The pullback lifts each geometric
point uniquely, and a lift centred on a rational section factors through it.
Thus the listed sections enumerate all these points exactly once. Over a
closed mark the points correspond to embeddings of its residue field, so
separability makes their number equal to the residue degree. Hence the list
length equals the sum of those degrees, including for empty support.

The [existence proof](../ArithmeticJets/SharpMordell/Splitting.lean) completes
both clauses of the archived splitting condition. In an algebraic closure of
the ground field, take the compositum of the normal closures of the prescribed
extension and all marked residue fields. This is a number field containing
an embedded copy of the prescribed extension. It realizes every embedding
of every marked residue field. Passing to a larger field cannot add embeddings,
since their number already equals the degree.

Take any point in the pulled-back support and use its own residue field as
the larger field. Its map to the original curve descends to a point over the
compositum. The pullback property lifts this point to a rational section with
the specified centre. The projection is finite, so the support is finite.
Enumerating it gives distinct sections, also when the list is empty. The
degree theorem above supplies the exact length. This removes splitting from
the geometric hypotheses without changing the height estimates.

- **Lean 4 Kernel Declarations:** `common_field`, `embeddings_descend`, `lift_section`, `change_curve`, `rational_over_mark`, `split_of_rational_support`, `splitting_exists`, `splitting_properties`, `geometry_iff_remaining`, `statement_iff_without_splitting`
- The finite-field model checks five choices of initial field and support, comparing every embedding on every element before and after extension to the field of order 64.

- **Lean 4 Kernel Declarations:** `section_unique`, `centre_injective`, `residue_structure_map`, `split_points`, `geometric_fiber_card`, `split_degree`, `splitting_iff_exists`
- The finite-field check counts Frobenius orbits of lengths one, two, three and six and tests when all their geometric points become rational.

Normality also shows that if a positive power vanishes at a mark, so does the
function itself. Hence the marked ideal in a Laurent expansion is radical and
the polynomial cutting out the marks is squarefree. Over a perfect field this
forces any list of roots in a linear factorization to have distinct entries.
The rational examples check coprimality with the derivative for all eight
subsets of marks of degrees one, two and three, including the empty subset.

The diagonal disc bound then transfers to all psi heights. For a pointed family,
the chosen finite set contains every bad prime. Multiplying by the degree over
the rationals converts the conductor to a sum over that set, and the tower law
gives the normalization in the pointed inequality. Computability of every fixed
nested bound and its domination of the specified Ackermann term are unconditional.
The proof keeps the original unweighted mass predicates.

- **Lean 4 Kernel Declarations:** `statement_iff_without_disc`, `stalk_integrally_closed`, `marked_degree`, `marked_squarefree`, `marked_roots_injective`, `marked_ideal_radical`, `disc_of_heights`, `SharpMordellConjecture.statement_iff`, `disc_sandwich`, `bounded_difference`, `pointed_of_disc`, `nested_computable`, `ack_le_nested`
- The verification suite checks the supplied definitions against a whitespace-normalized digest and tests the diagonal conversion using exact rationals.

### Pole orders in a pointed Laurent-series algebra

For a pointed Laurent-series algebra with $g$ gaps, every $k\ge 2g$ has a
[normalized pole representative](../ArithmeticJets/SharpMordell/PoleGaps.lean)
of order $-k$ and leading coefficient one. Indeed, if $k$ were a gap, every
pair $i,k-i$ would contain a gap since products add the orders of nonzero
series. The gaps and their reflections would cover $k+1$ integers, forcing
$k+1\le 2g$. At order zero the constant one works.

Under the order and leading-coefficient identities in the disc predicate,
rescaling the image gives the same normalization in its scalar span. This
supplies the algebraic witnesses throughout $[2g,4g]$. Bounding all their
coefficients at the given place remains open.

- **Lean 4 Kernel Declarations:** `gap_lt_twice_card`, `normalize_pole`, `pole_orders_add`, `lift_monic_pole`, `pointed_monic_pole`, `disc_span_monic_pole`
- The [finite checks](../scripts/verify_pole_gaps.py) enumerate 8,192 candidate gap sets and test two families attaining the largest possible gap $2g-1$.

### Generators of bounded pole order

Take one representative with leading coefficient one at each positive pole
order through $2g+1$. There are exactly $g+1$ such orders. Every choice
[generates the entire algebra](../ArithmeticJets/SharpMordell/PoleGenerators.lean)
over the coefficient field. In genus zero one simple pole suffices.

For $k>2g+1$ there are $k-1$ ways to write $k$ as an ordered sum of two
positive integers. The $g$ gaps rule out at most $2g$ of them. Multiplication
therefore supplies a monic representative at order $k$ from smaller orders.
Subtracting the appropriate scalar multiple cancels a leading term. A nonzero
remainder has smaller pole order, and positive Laurent orders are excluded
by the pointed-curve hypothesis. This proves generation by induction.

- **Lean 4 Kernel Declarations:** `pole_indices`, `split_pole_order`, `all_poles_of_small`, `pole_cancel`, `eq_of_small_poles`, `adjoin_pole_representatives`, `pointed_pole_generators`
- The [generation replay](../scripts/verify_pole_generators.py) checks 277 additive complements and cancels leading terms exactly on $y^2=x^3-x$ using $1+2x$ and $-1+2x+3y$.

---

## Testing the Sharp Mordell disc condition at finite places

In the [disc condition](../ArithmeticJets/SharpMordell/Defs.lean), keep the embedding,
scale, order and leading-coefficient identities fixed. At a nonarchimedean place
[Lean proves](../ArithmeticJets/SharpMordell/FiniteDisc.lean) that it suffices to find
monic poles with all coefficients of absolute value at most one for $2g\le k<4g$.
For $g>0$ this is equivalent to having such poles for every $k\ge 2g$.
In genus zero the original interval contains only zero, witnessed by one at every place.

Products stay in the same scalar span. Pole orders add, and the ultrametric inequality
bounds each finite coefficient sum by one. Subtracting $2g$ from any $k\ge 4g$
reduces the order until it lies in the initial interval. Constructing the initial
bounded witnesses remains open. The product argument fails for the ordinary absolute
value since the coefficient of $X$ in $(1+X)^2$ is two.

- **Lean 4 Kernel Declarations:** `disc_coeff_one`, `disc_coeff_mul`, `disc_span_mul`, `disc_window`, `disc_window_endpoint`, `bounded_disc_pole_zero`, `bounded_disc_pole_add`, `isDisc_zero_iff`, `isDisc_iff_short`, `isDisc_iff_all`, `finite_place_disc_iff`
- The [exact rational checks](../scripts/verify_finite_disc.py) test 1,200 positive-genus Laurent witnesses at four primes, cancellation at negative exponents and the genus-zero witness.

---

## Direct quadratic kernels for the weighted LCM

For [issue #2](https://github.com/agalatan/arithmetic-jets/issues/2) put
$`S(t)=\sum_{1\le j<t}(2j+1)\log \mathrm{lcm}(1,\ldots,j)`$.
[Lean proves](../ArithmeticJets/SmoothedLcm.lean) both bounds for integers in the indicated ranges.

$$
S(t)\ge\frac{33}{50}t^3-\frac{1301}{400}t^2\quad(t\ge16),
\qquad S(t)>\frac23t^3-t^2\sqrt t\quad(1\le t\le21513).
$$

The second conclusion uses the previous small cases below 16. For the remaining interval it suffices to check
$`t-(t/150+1301/400)^2>0`$ at the two endpoints by concavity.
At 21514 this comparison fails. That says nothing about failure of the LCM inequality itself.

### Impose the bound after summation

Take signed weights $a_d$ for $1\le d\le D$ and $Q>0$, with $\sum_d a_d/d=0$.
Let $`K(v)=\sum_{1\le j\le v}(1-j^2/v^2)`$ for $v>0$.
The certificate requires only

$$
G(y)=\sum_d a_d K(y/d)\le Q(1-y^{-2})\qquad(y\ge1).
$$

For the [Lean certificate](../ArithmeticJets/SmoothedKernel.lean), $Q=1200$, $D=16$ and $a_d=d z_d$, with

$$
z=(1200,-600,-400,0,-240,147,-87,-34,0,43,-6,-15,-51,15,57,-29).
$$

At seven, $\sum_d a_d\lfloor 7/d\rfloor=1473>1200$.
Thus the step-function test in [the earlier construction](SimultaneousMinima.tex) would discard this certificate. The earlier cubic coefficient was $0.620606\ldots$.

The [integer check](../ArithmeticJets/SmoothedFloor.lean) covers $1\le n\le192$ by kernel reduction. For $n\ge d$, putting $r=n-d\lfloor n/d\rfloor$ gives

$$
6d\left(n^2 K(n/d)-\frac{2n^3}{3d}+\frac{n^2}{2}\right)
=-d^2n+r(d-r)(6n+d-2r).
$$

The absolute value on the right is at most $d^2n$ since $r(d-r)\le d^2/4$.
Consequently the tail from $N\ge D$ follows whenever
$`M=Q+\frac12\sum_d a_d\ge0`$ and $`\sum_d |a_d|d/6+Q\le MN`$.
Here $\sum_d a_d=-2277$ and $\sum_d |a_d|d=63925$, so $N=193$ works.
Between consecutive integer knots the slack multiplied by $y^2$ is affine in $y^2$.
New terms vanish at the right endpoint, giving [all intermediate scales](../ArithmeticJets/SmoothedScale.lean).

### From the certificate to the cubic

Apply the certificate at $y=t/u$, multiply by $t^2\Lambda(u)$ and sum over $1\le u\le t$.
The [divisor transform](../ArithmeticJets/SmoothedTransform.lean) uses $`\sum_{u\mid m}\Lambda(u)=\log m`$ to give

$$
Q S(t)\ge t^2\sum_d a_d W(t/d),\qquad
W(x)=\sum_{1\le m\le x}(1-m^2/x^2)\log m.
$$

For $x\ge1$, the summand $f(u)=(1-u^2/x^2)\log u$ is concave on $[1,x]$ and vanishes at both ends.
On each cell $[a,b]$ of length at most one the secant bounds the integral from below.
Integrating the two endpoint tangents on their respective half-cells bounds the excess over the trapezoid by
$`(b-a)^2(f'(a)-f'(b))/8`$.
These [errors telescope](../ArithmeticJets/SmoothedTrapezoid.lean).
With $\theta=x-\lfloor x\rfloor$, the sum exceeds the composite trapezoid by
$`(1-\theta)f(\lfloor x\rfloor)/2\le\theta(1-\theta)/2`$, using $\log x/x\le1/2$.
The integral is $`x(2\log x/3-8/9)+1-1/(9x^2)`$ and the derivative drop is $`1-1/x^2+2\log x/x`$.
This proves the [uniform estimate](../ArithmeticJets/SmoothedError.lean)

$$
\frac34\le W(x)-x\left(\frac23\log x-\frac89\right)\le\frac98.
$$

The reciprocal moment cancels both common cubic terms. Center the interval at $15/16$ to obtain, for every integer $t\ge D$,

$$
S(t)\ge At^3-Bt^2,\qquad
A=-\frac{2}{3Q}\sum_d\frac{a_d}{d}\log d,\qquad
B=\frac{3\sum_d|a_d|-15\sum_d a_d}{16Q}.
$$

Here $\sum_d|a_d|=9431$. Factoring the log moment into six prime logs and bounding them by rational Taylor estimates gives $A\ge33/50$ in Lean.

### Larger certificates and verification

The [exact Python replay](../scripts/verify_smoothed_lcm.py) checks the small certificate independently and two [larger integer vectors](../scripts/smoothed_lcm.txt). In each block the first integer is $Q$, followed by $z_1,\ldots,z_D$. It accumulates the jumps $\sum_{d\mid n}a_d$ and their second moments, then uses the same tail inequality. Rational enclosures for the logarithms come from 16 terms of the series for twice the inverse hyperbolic tangent with a geometric tail after reduction to $[1,2]$.

| Support limit | Tail from | Lower bound for $A$ | Upper bound for $B$ | Strict target interval |
|---:|---:|---:|---:|---:|
| 16 | 193 | 0.66 | 3.2525 | 16 to 21,513 |
| 60 | 2,988 | 0.66366 | 10 | 200 to 100,000 |
| 880 | 382,959 | 0.666029 | 187 | 50,000 to 1,825,000 |

Each cubic bound holds for every integer $t\ge D$. The last two rows are exact rational certificates outside Lean. Their overlapping intervals give a second proof through 1,825,000 together with the small cases. The earlier [crossing scan](LcmCrossings.tex) reaches ten million by a different method.

To search, maximize $A$ subject to the integer knot constraints and the reciprocal moment, adding violated knots after each solve. Round $a_d/d$ on a common grid, restore the moment at index one and increase $Q$ as needed. Only the resulting integers enter verification. No solver or floating-point comparisons are needed in CI.

- **Lean 4 Kernel Declarations:** `smoothed_lcm_target`, `smoothed_lcm_lower`, `sqrt_margin`, `weighted_log_lcm_cubic`, `weighted_log_lcm_lower`, `sum_log_by_multiples`, `weighted_log_uniform`, `shape_sum_error`, `trapezoid_sum`, `trapezoid_cell`, `kernel_dilated`, `kernel_endpoint`, `prefix_verified`, `checkRamps_sound`, `step_overshoot`, `weight_moments`, `log_margin`, `ramp_scale`, `ramp_tail`, `ramp_error`
- Run `python3 scripts/verify_smoothed_lcm.py` or the [achievement suite](../scripts/verify_achievements.py).

### Möbius rigidity and the number of weights

[Lean proves](../ArithmeticJets/KernelRigidity.lean) a quantitative obstruction for [#160](https://github.com/agalatan/arithmetic-jets/issues/160). In this subsection divide the coefficients by $Q$, so that $Q=1$. Extend $a$ by zero outside a nonempty finite set $s$ of positive integers and put $K=|s|$. The two hypotheses are $\sum_d a_d/d=0$ and the integer inequalities

$$
H(n)=n^2-1-\sum_d a_d\sum_{1\le j\le n/d}(n^2-d^2j^2)\ge0
\qquad(n\ge1).
$$

Write $\delta=2/3-A$ for the deficit in the cubic coefficient and $\mu$ for the ordinary Möbius function. For **every** positive integer $N$,

$$
\sum_{n=1}^N\frac{|a_n-\mu(n)|}{n^3}\le\frac{105}{16}\delta,
\qquad
\delta\ge\frac{8}{2835K^2}.
$$

In particular, for a sequence whose cubic coefficients approach $2/3$, every fixed coefficient $a_n$ must converge to $\mu(n)$. The second bound holds even if the indices are arbitrarily large. If $B\ge0$ and $At^3-Bt^2$ itself strictly exceeds the target at $t>0$, then

$$
t<\left(\frac{2835}{8} K^2\right)^2.
$$

This restricts the signed-kernel method with this comparison. It gives no upper bound on the heights where the LCM inequality is true.

**Positive series.** Set $e_0=e_1=0$ and $`e_n=4H(n)/((n^2-1)(4n^2-1))`$ for $n\ge2$.
The [exact series](../ArithmeticJets/KernelDeficit.lean) is $\delta=\sum_{n\ge2}e_n$.
For the discrete proof, assign the values at $n,n+1$ on each cell the two positive weights

$$
\frac{3n+1}{3n^3(n+1)(2n+1)},\qquad
\frac{3n+2}{3n(n+1)^3(2n+1)}.
$$

The [interior coefficients](../ArithmeticJets/KernelMass.lean) add up to the factor multiplying $H(n)$ above. Summed from 1 to an endpoint $R$ over the cells with $n<R$, the mass of a single ramp $`\max(0,n^2-k^2)`$ with $1\le k\le R$ telescopes to $`2/(3k)-1/R+k^2/(3R^3)`$.
For $R=dm$ the ramps at multiples of $d$ therefore have total mass

$$
\frac1d\left(\frac23\sum_{j=1}^m\frac1j-\frac89+\frac1{6m}+\frac1{18m^2}\right).
$$

Pass to [common multiples](../ArithmeticJets/KernelLimit.lean) of all the indices. The reciprocal moment cancels the shared logarithm, Euler constant and constant term. Positivity identifies the limit with the full sum, including the correct endpoint weight.

**Divisor variation.** Let $`b_n=\sum_{d\mid n}a_d-\mathbf{1}_{n=1}`$. The [slope drop](../ArithmeticJets/KernelSlope.lean) of $H$ in the squared variable is $b_n$. Clearing the three adjacent denominators gives the [local identity](../ArithmeticJets/KernelVariation.lean)

$$
\frac{b_n}{n^3}=
\frac{n^2-1}{n^2}e_n-
\frac{(n-2)(2n-3)}{4n^2}e_{n-1}-
\frac{(n+2)(2n+3)}{4n^2}e_{n+1}.
$$

The three absolute multipliers are at most $1,1/2,15/4$ respectively. Summing costs at most $21\delta/4$. By [Möbius inversion](../ArithmeticJets/KernelConvolution.lean), $`|a_n-\mu(n)|\le\sum_{d\mid n}|b_d|`$. Summing over multiples costs at most another factor $5/4$, since $`1/k^3\le(1/(k-1)-1/k)/4`$ for $k\ge2$.

**Cardinality.** At least half the integers up to $3K$ are [squarefree](../ArithmeticJets/KernelSquarefree.lean). Multiples of four cost at most a quarter, and the sum over odd squares costs at most another quarter by $`1/(2k+1)^2\le1/(4k)-1/(4(k+1))`$ for $k\ge1$. Thus at least $K/2$ squarefree indices are missing. Each contributes at least $1/(3K)^3$ to the distance, proving the stated deficit.

**Prime weights.** When $1\in s$, a complementary estimate for every finite set $P$ of odd primes is

$$
\sum_{p\in P}\frac{\max(0,1+a_p)}{p(p^2-1)}\le\delta.
$$

The slope drop at $p$ is $a_1+a_p$. Nonnegative neighboring values bound its positive part using $e_p$, while $e_2=4(1-a_1)/15$ covers the total correction at one. This includes the prime tail beyond the largest index. Even within the support, the [Chebyshev block estimate](../ArithmeticJets/KernelBlock.lean) gives, for every integer $M\ge256$,

$$
\frac{M}{\log(8M)}
\le (8M)^3\delta+
\sum_{M<p\le8M,\ p\ \mathrm{prime}}\min(1,\max(0,-a_p)).
$$

- **Lean 4 Kernel Declarations:** `deficit_series`, `mass_gap_limit`, `mass_rampSum_mul`, `hasSum_knots`, `slope_gap_jump`, `variation_eq`, `local_variation`, `divisor_variation`, `inversion_bound`, `sum_divisor_bound`, `moebius_rigidity`, `squarefree_count`, `missing_squarefree`, `cardinal_deficit`, `cardinal_height`, `prime_budget`, `prime_tail_deficit`, `count_block`, `block_budget`
- [Exact replay](../scripts/verify_kernel_deficit.py) checks the finite mass formula, boundary correction, three-knot identity, inverse-cube sums and prime bounds using the certificates of #137 and extra signed examples. Run `python3 scripts/verify_kernel_deficit.py` or the achievement suite.


The open step is to construct a family whose deficit and quadratic loss work together.
For example, on every large block $T\le t\le4T$, it would suffice to find $D\le T$ with
$`2/3-A\le1/(4\sqrt T)`$ and $`B<\sqrt T/2`$.
This would make $`(2/3-A)t+B<\sqrt t`$ throughout the block. The finite certificates supply no such uniform construction.

---

## Unconditional CM Torsion Conjugation, Szpiro Tower Computability, and Sharp-to-Tower Domination

In [TorsionAndSzpiroReductions.lean](../ArithmeticJets/TorsionAndSzpiroReductions.lean), we preserve
the specification definitions of `TorsionConjecture` and `SzpiroConjecture`, cross-referencing
[CMConjugation.lean](../ArithmeticJets/CMConjugation.lean),
[ExplicitBounds.lean](../ArithmeticJets/ExplicitBounds.lean), and
[SzpiroAndSerreReductions.lean](../ArithmeticJets/SzpiroAndSerreReductions.lean) to discharge the
second top-level conjunct of each specification unconditionally and establish Kodaira–Ogg–Tate and
`SzpiroConjectureSharp` bridges:

1. **Unconditional `TorsionConjecture.TorsionPoints.CMFieldProperties` and Galois Scheme Action:**
   - Identifying `TorsionPoints.IsCM` with `ArithmeticJets.CMConjugation.IsCM`
     (`isCM_iff_cmConjugation`) yields `isCM_of_isOfFinOrder` and
     `isCM_of_mem_totallyReal_or_cmField`, proving `cmFieldProperties_holds` unconditionally and
     eliminating `CMFieldProperties` from `TorsionConjecture.Statement`
     (`torsionConjecture_statement_iff`; the uniform torsion bound `TorsionConjecture.Torsion`
     remains open).
   - On `GeometricPoint A`, we prove `TorsionPoints.arithmeticAction_refl`, contravariant
     composition `TorsionPoints.arithmeticAction_trans`, and Galois invariance
     `TorsionPoints.arithmeticAction_baseChangePoint` for every $K$-rational point lifted via
     `TorsionPoints.baseChangePoint`, together with `TorsionPoints.TorsionCM.mono`,
     `TorsionPoints.bound_mono` (including $d_1 = 0$), `primrec₂_bound`, and `computable₂_bound`.

2. **Unconditional `SzpiroConjecture.ConstantComputable`, Kodaira–Ogg–Tate Bounds, and
   `SzpiroConjectureSharp.OverField → SzpiroConjecture.OverField`:**
   - Transporting primitive recursiveness from `ArithmeticJets.ExplicitBounds` via
     `tower_eq_explicitBounds`, `sharpConstant_eq_explicitBounds`, and
     `szpiroFieldSharpConst_eq_explicitBounds` proves `primrec₂_tower`, `computable₂_tower`,
     `primrec_integerConstant`, `computable_integerConstant`, `primrec₂_sharpConstant`,
     `computable₂_sharpConstant`, `primrec_szpiroIndex`, `primrec₂_szpiroFieldSharpConst_sharp`,
     and `constantComputable_holds`, eliminating `ConstantComputable` from
     `SzpiroConjecture.Statement` (`szpiroConjecture_statement_iff`; `OverField` and
     `OverRationals` remain open).
   - For the local Kodaira–Ogg–Tate invariants in `ConductorCount` and `Corollaries`, we prove
     `KodairaSymbol.one_le_componentCount`, classify single-component symbols (`I₀, I₁, II`) in
     `KodairaSymbol.componentCount_eq_one_iff`, bound Ogg values and Tate-model conductor exponents
     (`oggValues_le_disc_valuation`, `conductorExponent_le_of_tateForm`,
     `conductorExponent_eq_zero_of_good_tateForm`,
     `conductorExponent_le_one_of_multiplicative_tateForm`), and combine `condExp_le_two_mul_minDiscOrd`
     with `SzpiroConjectureSharp.Corollaries.finite_support_minDiscOrd` to prove
     `logMinDisc_nonneg`, `logTameCond_nonneg`, and `logTameCond_le_two_mul_logMinDisc`
     ($\log N_{\mathrm{tame}}(W) \le 2 \log \Delta_{\min}(W)$ whenever $\Delta_W \neq 0$).
   - Proving $(d + 3)!^{160} (36 m + 42)^2 \le \mathrm{tower}(3,\; d + 36 m + 40)$
     (`sharpOverField_inner_le_tower3`, with $100(d + 1) = 2 + (100 d + 98)$) establishes
     `sharpOverFieldConst_le_szpiroConst`:
     $7 \cdot 2^{2^{(d+3)!^{160}(36m+42)^2}} + 72 \le 7 \cdot \mathrm{sharpConstant}(d, 36m + 40) + 72$
     for all $d, m \in \mathbb{N}$, yielding direct bridges `overField_of_sharpFieldConst`,
     `overField_of_szpiroConjectureSharp`, and `overField_of_generalisedSzpiroSharp` from
     `SzpiroConjectureSharp.OverField` to `SzpiroConjecture.OverField`.

- **Lean 4 Kernel Declarations:** `TorsionConjecture.isCM_of_isOfFinOrder`, `TorsionConjecture.isCM_of_mem_totallyReal_or_cmField`, `TorsionConjecture.cmFieldProperties_holds`, `TorsionConjecture.torsionConjecture_statement_iff`, `TorsionConjecture.TorsionPoints.arithmeticAction_refl`, `TorsionConjecture.TorsionPoints.arithmeticAction_trans`, `TorsionConjecture.TorsionPoints.arithmeticAction_baseChangePoint`, `TorsionConjecture.TorsionPoints.TorsionCM.mono`, `TorsionConjecture.TorsionPoints.bound_mono`, `TorsionConjecture.primrec₂_bound`, `TorsionConjecture.computable₂_bound`, `SzpiroConjecture.primrec₂_tower`, `SzpiroConjecture.computable₂_tower`, `SzpiroConjecture.primrec_integerConstant`, `SzpiroConjecture.computable_integerConstant`, `SzpiroConjecture.primrec₂_sharpConstant`, `SzpiroConjecture.computable₂_sharpConstant`, `SzpiroConjecture.constantComputable_holds`, `SzpiroConjecture.szpiroConjecture_statement_iff`, `SzpiroConjecture.ConductorCount.KodairaSymbol.one_le_componentCount`, `SzpiroConjecture.ConductorCount.KodairaSymbol.componentCount_eq_one_iff`, `SzpiroConjecture.ConductorCount.oggValues_le_disc_valuation`, `SzpiroConjecture.ConductorCount.conductorExponent_le_of_tateForm`, `SzpiroConjecture.ConductorCount.conductorExponent_eq_zero_of_good_tateForm`, `SzpiroConjecture.ConductorCount.conductorExponent_le_one_of_multiplicative_tateForm`, `SzpiroConjecture.Corollaries.condExp_le_two`, `SzpiroConjecture.Corollaries.condExp_eq_zero_iff`, `SzpiroConjecture.Corollaries.condExp_le_two_mul_minDiscOrd`, `SzpiroConjecture.Corollaries.logMinDisc_nonneg`, `SzpiroConjecture.Corollaries.logTameCond_nonneg`, `SzpiroConjecture.Corollaries.logTameCond_le_two_mul_logMinDisc`, `SzpiroConjecture.tower_mono`, `SzpiroConjecture.sharpConstant_mono`, `SzpiroConjecture.sharpConstant_le_szpiroFieldSharpConst`, `SzpiroConjecture.SzpiroFieldSharpWith.mono`, `SzpiroConjecture.primrec₂_sharpOverFieldConst`, `SzpiroConjecture.computable₂_sharpOverFieldConst`, `SzpiroConjecture.sharpOverFieldConst_le_szpiroConst`, `SzpiroConjecture.overField_of_sharpFieldConst`, `SzpiroConjecture.overField_of_szpiroConjectureSharp`, `SzpiroConjecture.overField_of_generalisedSzpiroSharp`
- **Executable CI Verification:** [`scripts/verify_torsion_and_szpiro.py`](../scripts/verify_torsion_and_szpiro.py) tests root-of-unity inverse conjugation across $1 \le n \le 24$, uniform conjugation on $\mathbb{Q}(\sqrt{2})$ and $\mathbb{Q}(\sqrt{2}, i)$ alongside the non-CM counterexample $\mathbb{Q}(\sqrt[3]{2})$, positive-base surrogate monotonicity for `TorsionPoints.bound` (including $d = 0$), Kodaira component-count and Ogg-valuation inequalities across all 8 Kodaira symbol families, local/global tame-conductor vs minimal-discriminant bounds, every inequality step of `sharpOverFieldConst_le_szpiroConst` across $0 \le d \le 8$, $0 \le m \le 10$, and exact 1-to-1 `AuditAxioms.lean` coverage across all 56 propositions.

---

## Simultaneous jet minima and the weighted LCM sum

Let $L(j) = \mathrm{lcm}(1, \ldots, j)$ and $`S(t) = \sum_{1 \le j < t} (2j+1)\log L(j)`$. For the even-level congruences $f(x + p^{2i}) \equiv f(x)$ modulo $p^i$, the Newton modulus at $k$ is $L(\lfloor\sqrt{k}\rfloor)$. The block $[j^2, (j+1)^2)$ has $2j+1$ elements, so the Newton lattice of degree below $t^2$ has covolume exactly $\exp S(t)$. On the long grid $Y = t^8$ the binomially normalized product of the zero-prefix minima equals this covolume. On every grid $Y \ge t^2 - 1$ the unnormalized product has it as a lower bound. The bound is strict when $t \ge 2$ and $Y > t^2 - 1$, since the last minimum alone is $M_{t^2-1}\binom{Y}{t^2-1}$. On the minimal grid it is an equality at $t = 2$ but strict at $t = 4$, where $Y = 15$ gives $8\exp S(4)$. On the minimal grid the target becomes a successive-minima inequality up to $\log((t^2-1)!)$.

Without the zeta function, the divisibility of $L(m)$ by $k\binom{m}{k}$ gives $2^{m-1} \le L(m)$ and, for every $t \ge 1$,

$$
S(t) \ge \left(\frac{2}{3}t^3 - \frac{3}{2}t^2 - \frac{1}{6}t + 1\right)\log 2.
$$

The exponent-one target $S(t) > \frac{2}{3}t^3 - t^{5/2}$ is proved in the kernel for $1 \le t \le 25$. The [research note](SimultaneousMinima.pdf) adds the Chebyshev and one-sided factorial kernels (cubic coefficients $0.614195$ and $0.620606$) and explains why the remaining $t^{5/2}$ error has the strength of the Riemann hypothesis. The target for all $t$ remains open.

- **Lean 4 Kernel Declarations:** `joint_newton_covolume_prod`, `joint_newton_covolume_eq_weighted_lcm`, `shortGridWitness_vandermonde_sum`, `mul_choose_dvd_lcmUpTo`, `two_pow_pred_le_lcmUpTo`, `zeta_free_weighted_lcm_cubic_lower_exact`, `log_lcmUpTo_succ_sub`, `lcm_rh_target_one_to_twentyFive`
- **Executable CI Verification:** `verify_issue2_simultaneous_minima` runs [`scripts/verify_simultaneous_minima.py`](../scripts/verify_simultaneous_minima.py) for $1 \le t \le 10^5$ and checks the note's Lean citations.

---

## The exact Newton modulus of the square-shift jets

Fix a grid $\{0,\ldots,Y\}$. Call $f:\mathbb N\to\mathbb Z$ a square-shift jet if
$f(x+p^{2i})-f(x)$ is divisible by $p^i$ for every prime $p$, every $i\ge 1$ and every $x$ with
$x+p^{2i}\le Y$. Write $L(s)=\mathrm{lcm}(1,\ldots,s)$ and $M_k=L(\lfloor\sqrt k\rfloor)$.
[SquareJetModulus.lean](../ArithmeticJets/SquareJetModulus.lean) proves that for $k\le Y$ the
values $f(k)$ of the jets vanishing on $0,\ldots,k-1$ are exactly the multiples of $M_k$.
This is the modulus assumed at the start of
[issue #2](https://github.com/agalatan/arithmetic-jets/issues/2).

For necessity, if $p^i\le\sqrt k$ then $p^i$ divides $f(k)-f(k-p^{2i})=f(k)$. Every
$n\le\sqrt k$ is a product of such prime powers. For sufficiency, take $M_k\binom{x}{k}$.
Vandermonde's identity writes its increment under a shift by $q=p^{2i}$ as a sum of terms
$M_k\binom{q}{j}\binom{x}{k-j}$ with $1\le j\le k$. Since $j\binom{q}{j}=q\binom{q-1}{j-1}$,
the binomial $\binom{q}{j}$ is divisible by $q/\gcd(q,j)$. Put $e=\lfloor\log_p\sqrt k\rfloor$,
so that $p^e\mid M_k$. The gcd is a power $p^b$ with $b\le 2i$, and $p^b\le j\le k<p^{2e+2}$
gives $b\le 2e+1$. Hence $b\le e+i$, and $p^i$ divides $p^{e+2i-b}$.

Two consequences need no bound on the degree of $f$ and hold on every grid.

- A nonzero jet with zero prefix of length $k$ takes a value of absolute value at least
  $M_k$. Indeed its first nonzero index $m$ satisfies $m\ge k$ and $M_m\mid f(m)$. On the
  grid $\{0,\ldots,k\}$ the bound is attained.
- Choose one such jet for each $1\le k<t^2$ on a common grid, with sup norms $A_k$. Then
  $\prod_k A_k\ge\prod_{j<t}L(j)^{2j+1}$, and the logarithm of the right side is the weighted
  sum $S(t)$ of the issue.

The product bound loses nothing against the covolume. It gives no information on the size of
$S(t)$ itself, and the inequality $S(t)>\frac{2}{3}t^3-t^{5/2}$ remains open. The exact minimum
on grids longer than $k$ is not determined here.

- **Lean 4 Kernel Declarations:** `IsSquareJet`, `prime_pow_dvd_of_prefix`, `dvd_of_prefix`, `lcmUpto_sqrt_dvd`, `prime_pow_dvd_lcmUpto_mul_choose`, `newton_isSquareJet`, `newton_modulus_exact`, `exists_lcmUpto_le_natAbs`, `minimal_grid_attained`, `joint_product_lower`, `weighted_lcm_le_sum_log`
- The [exact replay](../scripts/verify_square_jet_modulus.py) checks the witness at all levels for $k\le 40$ on grids of length $k+140$, finds the modulus by direct search for $k\le 121$, and confirms that removing any prime factor from $M_k$ breaks a congruence.

---

## Zilber–Pink model-height reductions & Néron–semiabelian abelian height bridges

In [ZilberPinkHeightsAndAbelianHeights.lean](../ArithmeticJets/ZilberPinkHeightsAndAbelianHeights.lean), the specification definitions of `ZilberPinkHeights` (`PureShimura`, `OptimalSubvarieties`, `MixedShimura`, `PureShimuraBounds`, `MixedShimuraBounds`, `MixedShimuraBounds.Models`) and `HeightConjecture` (`TopFormModel`, `AbelianVariety`, `IsCompositum`, `Neron`, `Dual`, `Semiabelian`) are formalized verbatim and connected by unconditional structural, recursion-theoretic, and cross-archive reductions:

- **`ZilberPinkHeights` $\to$ `ZilberPinkConjecture` Pure & Mixed Shimura Deductions:** Proves upward parameter monotonicity for `PureShimuraBounds.SizeAtMost`, `CutOutOverIntegers`, and `ProjectiveModel` and for `MixedShimuraBounds.HeightAtMost`, `Small`, `Index`, `Models.SizeAtMost`, `Models.AlgebraicOfSize`, `Models.CutOutOverIntegers`, and `Models.Model`, together with primitive recursiveness and computability of every fixed-level Ackermann slice `ack m` (`primrec_ack_slice`), `iteratedTower` (`primrec_iteratedTower`), `towerBound` (`primrec_towerBound`), and both `ackermannBound` functions (`primrec_ackermannBound_iter12`). Identifying `ZilberPinkHeights.PureShimura` with `ZilberPinkConjecture.PureShimura` (`ofConjectureLattice`, `optimal_ofConjecture_iff`), specializing `PureShimuraBounds.ModelHeights` at $M = 3$, $`s = \max(s_0, 3)`$, and $e = 1$ proves, for every period point $`J_0 \in \mathrm{periodPoints}(L)`$ and arithmetic subgroup $\Gamma$ (`Arithmetic L J₀ Γ`), finiteness of optimal subvarieties on every closed locus and subvariety (`modelHeights_imp_closed_optFinite`, `modelHeights_imp_pure_optFinite`) and deduces `ZilberPinkConjecture.PureShimura.AtypFinite` under `WellDefined` (`modelHeights_imp_pure_atypFinite`, `statement_imp_pure_zilberPink`). For any mixed Shimura datum $D$, Noetherian finite generation of $D.u$ supplies an unconditional `MixedShimuraBounds.Small D s₀` bound (`exists_small_datum`), and for every period point $`\mu_0 \in \mathrm{periodPoints}(D)`$ and congruence level $N > 0$, `MixedShimuraBounds.Models.Heights` produces an arithmetic level $N$ subgroup $\Lambda$ (`Index.toArithmetic`) and finite coordinate map $\theta$ (`Fintype κ`) such that every arithmetic overgroup $\Gamma \ge \Lambda$ (in particular $\Gamma = \Lambda$) has finitely many optimal subvarieties `{W | OptimalWithin D μ₀ Γ V W}` inside every `Closed` locus $V$ satisfying `CutOutOverIntegers D μ₀ θ b V` (`heights_imp_exists_level_model_optFinite`). The effective height conjectures `ZilberPinkHeights.Statement` and structural `WellDefined` axioms themselves remain open.
- **`HeightConjecture` Monotonicity, Conductor-Discriminant Positivity, & Néron–Semiabelian Model-Independence:** Proves upward monotonicity of `Neron.DegreeBelow`, `Neron.Eventually`, `Semiabelian.bounds` (`bounds_upward_closed`), `Semiabelian.StableHeightWith`, and `Dual.StableNeronHeightWith`, primitive recursiveness and computability of $(g, n, d) \mapsto \mathrm{ack}(28, g + n + d + 5)$ (`primrec_heightConjectureConst`, `computable_heightConjectureConst`), and unconditional nonnegativity of the normalized bad-reduction and discriminant logarithmic factor $`L_S(K) = (\sum_{w \in S} \log N(w) + \log\lvert\mathrm{discr}\;K\rvert) / [K : \mathbb{Q}] \ge 0`$ (`conductorDiscrLog_nonneg`), making the slope term $`(g / 2 + 1 / (n + 1)) L_S(K)`$ antitone in $n$ (`forAllVarieties_mainTerm_antitone`). Under `Semiabelian.DegreeIsStable`, for every regular top-form model $m$ (`m.Regular`) and compositum base change $(L, A')$ admitting semiabelian-reduction models $`\mathcal{G}_1, \mathcal{G}_2`$, all smooth models $`\mathcal{N}_1, \mathcal{N}_2`$ satisfying $`\mathcal{N}_i.\mathrm{IsNeron} \lor \mathcal{N}_i = \mathcal{G}_i`$ share the identical `DegreeBelow` interval $`[\mathrm{stableHeight}(m), \infty)`$ (`degreeBelow_set_eq_Ici`, `degreeBelow_model_iff`), attaining their least element and `sInf` at `stableHeight m` (`isLeast_degreeBelow`, `sInf_degreeBelow_eq`), and `DegreeIsStable ∧ StableHeightWith C` implies the explicit Néron/semiabelian `DegreeBelow` upper bound across all base changes admitting semiabelian reduction (`degreeBelow_of_stable`). The five top-level clauses of `HeightConjecture.Statement` themselves remain open.
- **Lean 4 Kernel Declarations:** `primrec_ack_slice`, `iteratedTower`, `ProjectiveModel`, `ModelBound`, `ModelHeights`, `HeightsAtMost`, `primrec_iteratedTower`, `primrec_towerBound`, `primrec_ackermannBound_iter12`, `ofConjectureLattice`, `optimal_ofConjecture_iff`, `modelHeights_imp_closed_optFinite`, `modelHeights_imp_pure_optFinite`, `modelHeights_imp_pure_atypFinite`, `statement_imp_pure_zilberPink`, `exists_small_datum`, `heights_imp_exists_level_model_optFinite`, `TopFormModel`, `AbelianVariety`, `SmoothModel`, `DegreeBelow`, `HasSemiabelianReduction`, `DegreeIsStable`, `StableHeightWith`, `StableNeronHeightWith`, `conductorDiscrLog_nonneg`, `forAllVarieties_mainTerm_antitone`, `bounds_upward_closed`, `degreeBelow_set_eq_Ici`, `degreeBelow_model_iff`, `isLeast_degreeBelow`, `sInf_degreeBelow_eq`, `degreeBelow_of_stable`, `primrec_heightConjectureConst`, `computable_heightConjectureConst`
- **Executable CI Verification:** [`scripts/verify_zilber_pink_heights_and_abelian.py`](../scripts/verify_zilber_pink_heights_and_abelian.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## 7. Carlson–Griffiths / Poincaré Pluricanonical Capacity: Eliminating the Puncture Loss

- **Context & Problem Solved:** Unweighted archimedean $L^{2/m}$ mass constraints $`\int_{X_v(\mathbb{C})} \lvert\omega_v\rvert^{2/m} \le 1`$ (as in Alpöge's `HasUnitMass` / `C.mass` specification) force logarithmic pluricanonical forms into $`H^0(X_v, m(K_X + D) - D)`$, incurring a $-\frac{1}{2}\log\log c$ deficit as $P = 1/c \to D$ on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ because the radial integral $`\int_\varepsilon^1 \frac{dr}{r(1 - \log r)} = \log(1 - \log\varepsilon)`$ diverges as $\varepsilon = 1/c \to 0^+$. Introducing the Carlson–Griffiths / Poincaré log-singular weight $`\prod_{i=1}^r (1 - \log\lVert s_i\rVert)^{-2}`$ makes the critical radial primitive bounded by $1$ uniformly across all $c \ge 1$, recovering $`h_{K_X + D}(P) + O(1)`$ with zero puncture loss.
- **Mathematical Statement:** On $0 < \varepsilon \le 1$, compare the Carlson–Griffiths radial integral against the unweighted logarithmic radial integral:

  ```math
  F_{\mathrm{CG}}(\varepsilon) = \int_\varepsilon^1 \frac{dr}{r(1 - \log r)^2} = 1 - \frac{1}{1 - \log\varepsilon}, \qquad F_{\mathrm{unw}}(\varepsilon) = \int_\varepsilon^1 \frac{dr}{r(1 - \log r)} = \log(1 - \log\varepsilon).
  ```

  1. **Exact Primitives & Uniform $O(1)$ Bound:** For every $c \ge 1$ ($\varepsilon = 1/c \in (0, 1]$), $`0 \le F_{\mathrm{CG}}(1/c) = \frac{\log c}{1 + \log c} < 1`$, aligning archimedean integrability with the full logarithmic section space $`H^0(X_v, m(K_X + D))`$ and yielding $`\mathcal{K}^{\mathrm{CG}}(X, D; P) = h_{K_X + D}(P) + O(1)`$ uniformly on $(X \setminus D)(K)$.
  2. **Unweighted Puncture Divergence:** By contrast, for every $M \in \mathbb{R}$ there exists $c > 1$ (e.g. $c = e^{e^M}$) such that $`F_{\mathrm{unw}}(1/c) = \log(1 + \log c) \ge M`$, producing the $-\frac{1}{2}\log(1 + \log c)$ capacity loss in unweighted $L^{2/m}$ norms.
- **Proof Idea:** Differentiating $r \mapsto (1 - \log r)^{-1}$ gives $\frac{1}{r(1 - \log r)^2}$ on $r \in (0, 1]$ (where $1 - \log r \ge 1 > 0$), while differentiating $r \mapsto -\log(1 - \log r)$ gives $\frac{1}{r(1 - \log r)}$; evaluating at $\varepsilon = 1/c$ gives $1 - \frac{1}{1 + \log c} \in [0, 1)$ vs. $\log(1 + \log c) \to +\infty$.
- **Lean 4 Kernel Declarations:** `cgRadialPrimitive`, `unweightedRadialPrimitive`, `cgRadialPrimitive_hasDerivAt`, `unweightedRadialPrimitive_hasDerivAt`, `carlson_griffiths_uniform_bound`, `unweighted_puncture_diverges`
- **Executable CI Verification:** `verify_achievement_7_carlson_griffiths` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §7, Theorem 7.2

### Local pole threshold and polydisk averages

For $0<R\leq 1$ and $m>0$, the radial density
$r^{1-2a/m}/(1-\log r)^2$ is integrable on $(0,R)$ exactly when $a\leq m$.
At equality its integral is $1/(1-\log R)$. Above the threshold, comparison
with a divergent power proves necessity even for an arbitrarily small excess.

For a holomorphic coefficient $f$ on a neighborhood of a closed affine polydisk,
$\lvert f(x)\rvert^p$ at the center is bounded by the iterated normalized circle
mean over the distinguished boundary of the parameter polydisk for every
$p>0$, including $p=2/m$. The affine map can send boundary parameters to
interior points. For example, with directions $1,1$ the parameter pair
$(1,-1)$ maps to the center of the image disk.
Jensen's formula and a rescaled logarithm handle zeros on the circles.
Induction averages independent angular variables along the given directions.

These are local results. Passing from angular means to weighted chart volume
and then to global adelic heights requires further arguments. The weighted
density differs from the unweighted mass in the Sharp Mordell specification.

- **Lean 4 Kernel Declarations:** `radial_endpoint`, `radial_integrable_iff`, `radial_pole_iff`, `norm_rpow_le_circleAverage`, `norm_rpow_le_torusAverage`
- The existing §7 numerical check now includes endpoint complements and two-variable angular means.

---

## 8. Flag-Truncated Cartan–Wronskian Hierarchy, Cauchy–Mirimanoff Attainment, & the Plane Exceptional Cubic

- **Context & Problem Solved:** Classical untruncated Cartan–Second Main Theorem counting functions weight each contact fiber $b \in S$ by $`n r_b - \binom{r_b}{2}`$, overcounting high-multiplicity and simple-root configurations alike. Using two-flag Wronskian Smith normal forms and supermodularity of $\min$, we establish the coefficient-1 flag-truncated hierarchy $`\mathcal{K}(P) \le N_{\mathrm{Smith}}^{(n)}(\gamma, D) + C_n(2g_B - 2) \le N_{\mathrm{flag}}^{(n)}(\gamma, D) + C_n(2g_B - 2)`$, prove **exact equality** across the two-parameter Cauchy–Mirimanoff curve family $`\gamma_{d, N}`$ for all odd $d \ge 3$ and all $N \ge 1$ (where untruncated Cartan is loose by $\ge 2N$ for all odd $d \ge 5, d \ne 7$), and construct an infinite unconditional $\mathbb{Q}$-rational family on the plane exceptional cubic $Y^3 = 27 X Z (X + Y + Z)$ (`Exceptional` $7$ in `BombieriLangHeights.lean`).
- **Mathematical Statement:**
  1. **Supermodular Flag-Truncated Rearrangement:** For $r$ contacts with $`e_0 \ge \cdots \ge e_{r-1}`$ and distinct nonnegative orders $k_i \le n$, $`\sum_{i=0}^{r-1} \min(k_i, e_i) \le \sum_{i=0}^{r-1} \min(n - i, e_i) \le \sum_{i=0}^{r-1}(n-i)`$.
  2. **Cauchy–Mirimanoff Exact Attainment & Strict Cartan Slack:** On $\mathbb{P}^2 \setminus \{XYZ(X+Y+Z) = 0\}$, $`\gamma_{d, N}(t) = [-t^{dN} : (1 - t^N)^d + t^{dN} - 1 : 1]`$ (odd $d \ge 3, N \ge 1$) satisfies $(1 - T)^d + T^d - 1 = 0$ at $T \in \{0, 1\}$, attains exact equality $`\mathcal{K}(\gamma_{d, N}) = dN = N_{\mathrm{flag}}^{(2)}(\gamma_{d, N}, D) - 6`$, and has untruncated Cartan slack $`\ge (d - 3 - 4\cdot\mathbf{1}_{6 \mid (d-1)})N \ge 2N`$ for every odd $d \ge 5$ with $d \ne 7$.
  3. **Unconditional $\mathbb{Q}$-Rational Points on the Exceptional Cubic:** For any $a + b = c$ in a commutative ring $R$, $(X, Y, Z) = (a^3, 3abc, -c^3)$ satisfies $X + Y + Z = -b^3$ and $Y^3 = 27 X Z (X + Y + Z)$, lying outside $XYZ(X+Y+Z) = 0$ whenever $3, a, b, c$ are non-zero in a domain (giving infinitely many primitive $\mathbb{Q}$-points via $a = 2^N, b = 3^M, c = 2^N + 3^M$).
  4. **Arithmetic counts on the cubic.** For a prime other than 3 dividing the triple to order $e$, the flag cost is 3. Componentwise level-two truncation contributes 4 when $e\ge 2$ and 3 otherwise. At 3 both costs are 1 when 3 does not divide the triple, and they are 3 and 4 respectively when it does. See the arithmetic counts remark in §8 for the unbounded discrepancy in the balanced family.
- **Proof Idea:** Polynomial identity $(a + b)^3 - a^3 - 3ab(a + b) = b^3$ immediately gives $X + Y + Z = -b^3$ and $(3abc)^3 = 27 a^3 b^3 c^3 = 27(a^3)(-c^3)(-b^3)$, while Cauchy–Mirimanoff root multiplicities of $`Y_d(S) = (1 - S)^d + S^d - 1`$ belong to $\{1, 2\}$ (equal to $2$ only at primitive sixth roots $\xi = e^{\pm i\pi/3}$ when $`6 \mid (d - 1)`$), so $\min(2, e) = e$ holds at every root of $`Q_d(t^N)`$.
- **Lean 4 Kernel Declarations:** `exceptional_cubic_parametrization`, `exceptional_cubic_outside_boundary`, `cauchy_mirimanoff_poly_roots`, `cauchy_mirimanoff_flag_exact_and_slack`, `min_supermodular`, `flag_truncated_rearrangement_le`, `flag_truncated_le_cartan_untruncated`
- **Executable CI Verification:** `verify_achievement_8_cauchy_mirimanoff_and_cubic` in [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
- **Manuscript Reference:** [`ArithmeticJetTheory.pdf`](../ArithmeticJetTheory.pdf) §8, Theorem 8.1

---

## Unconditional Cofinal Positivity & Prime-Power Crossing Equivalence for Weighted LCM Sums

- **Context & Problem Solved:** In [`ArithmeticJets/LcmCrossings.lean`](../ArithmeticJets/LcmCrossings.lean), the prime-power crossing reduction `LcmCrossings.all_iff_crossings` assumed the cofinal positivity hypothesis `hcof : ∀ t : ℕ, 1 ≤ t → ∃ b ≥ t, 0 < LcmCrossings.slack b` whose analytic proof was sketched separately in [`docs/LcmCrossings.tex`](LcmCrossings.tex). In [`ArithmeticJets/LcmCrossingsCofinal.lean`](../ArithmeticJets/LcmCrossingsCofinal.lean), we formalize a 100% Zeta-free and measure-theory-free proof of Lemmas 3 and 4 and Theorem 1 of `docs/LcmCrossings.tex`, discharging `hcof` unconditionally. (Global positivity at all prime-power crossings—equivalent at $c = 1$ to the RH-scale weighted LCM inequality—remains open.)
- **Mathematical Statement:** Let $`\mathrm{slack}(n) = \sum_{j=0}^{n-1}(2j+1)\log\mathrm{lcm}(1,\ldots,j) - \left(\frac{2}{3}n^3 - n^{5/2}\right)`$ and let `LcmCrossings.Crosses q` denote $`\psi(q-1) < q - \frac{5}{4}\sqrt{q} < \psi(q)`$.
  1. **Elementary Chebyshev & Error Floor Bounds:** For every real $x \ge 1$, $`\psi(x) < 3x`$, $`F(x) = \sum_{1 \le n \le x}\Lambda(n)(1 - n^2/x^2) \le 2x`$, and $`E(x) = \frac{2}{3}x - F(x) \ge -\frac{4}{3}x`$.
  2. **Finite-Window & Cofinal Positivity:** For every integer $N \ge 9$, there exists an integer $`b \in [N, 64N^2]`$ with $`\mathrm{slack}(b) > 0`$; consequently, for every integer $t \ge 1$, there exists $b \ge t$ with $`\mathrm{slack}(b) > 0`$.
  3. **Explicit $< 64t^2$ Witness & Unconditional Crossing Equivalence:** Every failure $`\mathrm{slack}(t) \le 0`$ at $t \ge 1$ admits a prime-power crossing $`1 < q < 64t^2`$ with $`\mathrm{slack}(q) \le \mathrm{slack}(t)`$; hence, with zero extra hypotheses, $`\mathrm{slack}(n) > 0`$ for all $n \ge 1$ if and only if $`\mathrm{slack}(q) > 0`$ at every prime-power crossing $q > 1$.
- **Proof Idea:** The potential $`H(y) = \frac{2}{3}(y-1) - \sum_{1 \le n \le y}\Lambda(n)\!\left(\log\frac{y}{n} - \frac{1}{2}(1 - \frac{n^2}{y^2})\right)`$ is everywhere $C^1$ on $(0, \infty)$ with classical derivative $H'(u) = E(u)/u$ even across integer nodes. Finite divisor grouping via $\sum_{d \mid k}\Lambda(d) = \log k$ cancels the alternating sum $`I(M) = \sum_{k=1}^M (H(\frac{2M}{2k-1}) - H(\frac{2M}{2k}))`$ against elementary Mean-Value-Theorem trapezoid sums, giving $`I(32N^2) \le N + \frac{51}{4}`$ for $N \ge 9$, whereas failure across $[N, 64N^2]$ forces $`I(32N^2) \ge \frac{248}{75}N + \frac{5}{6}`$ from the $k = 1$ window $[32N^2, 64N^2]$.
- **Lean 4 Kernel Declarations:** `ArithmeticJets.LcmCrossingsCofinal.psi_lt_three_mul`, `ArithmeticJets.LcmCrossingsCofinal.weightedF_le_two_mul`, `ArithmeticJets.LcmCrossingsCofinal.neg_four_thirds_mul_le_errE`, `ArithmeticJets.LcmCrossingsCofinal.slack_eq_sq_mul_sqrt_sub_errE`, `ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_altPotH`, `ArithmeticJets.LcmCrossingsCofinal.sum_phiPot_div_eq_psiLog`, `ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_eq_closed`, `ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_upper_linear`, `ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_lower_of_all_nonpos`, `ArithmeticJets.LcmCrossingsCofinal.exists_pos_slack_in_Icc`, `ArithmeticJets.LcmCrossingsCofinal.cofinal_pos_slack`, `ArithmeticJets.LcmCrossingsCofinal.unconditional_failure_witness_lt_64_sq`, `ArithmeticJets.LcmCrossingsCofinal.all_pos_slack_iff_crossings_unconditional`
- **Executable CI Verification:** [`scripts/verify_lcm_crossings_cofinal.py`](../scripts/verify_lcm_crossings_cofinal.py) (invoked by [`scripts/verify_achievements.py`](../scripts/verify_achievements.py))

---

## Extended RH over the rational field

The rational-field clause of the extended Riemann hypothesis is equivalent to
Mathlib's Riemann hypothesis. In particular, the full all-fields statement
implies classical RH without any assumption about Dedekind quotients.

Over $\mathbb Q$, there is [one integral ideal of each norm](../ArithmeticJets/RationalIdealSeries.lean).
The series therefore agrees with Riemann zeta for $\Re(s)>1$. Assigning the residue
$1$ at $s=1$ makes $(s-1)\zeta(s)$ [entire](../ArithmeticJets/RiemannRegularized.lean).
The identity theorem forces any entire witness to be this function. Away from the
pole its zeros agree with those of zeta, and the zeros with $\Re(s)\le 0$ are
exactly the negative even integers.

For any number field $K$, suppose an entire $g$ satisfies $g(s)\zeta(s)=\zeta_K(s)$
on $\Re(s)>1$. Multiplication by the regularized Riemann zeta gives the entire
witness for $K$. Its zero condition is equivalent to classical RH together with
$\Re(s)=1/2$ for every zero of $g$ with positive real part.
The [all-fields equivalence](../ArithmeticJets/RationalERH.lean) assumes the
existence of such quotients over $\mathbb Q$. It leaves RH and the quotient zero tests open.

- **Lean 4 Kernel Declarations:** `rational_ideal_count`, `rational_dedekind_eq`, `regularized_entire`, `regularized_zeros_iff`, `rational_unique`, `rational_erh_iff`, `rh_of_erh`, `field_erh_iff_of_quotient`, `erh_iff_of_quotients`
- The [CI replay](../scripts/verify_achievements.py) checks the finite coefficient identity for $\mathbb Q(i)$ by counting Gaussian ideals directly and comparing with the divisor sum of the character modulo four.

---

## Artin holomorphy for representations without fixed vectors

For each finite Galois extension $L/K$, the [direct-sum argument](../ArithmeticJets/ArtinSplitting.lean)
proves that the archived Artin conjecture for this extension is equivalent to
entire continuation for every finite-dimensional complex representation $V$
whose only vector fixed by **all** group elements is zero.

For a stable decomposition $V=U\oplus W$, uniqueness of the two components
splits the inertia-fixed space at each prime. Using the same prime and
Frobenius lift in both summands makes the local determinant a product.
Multiplying the two entire witnesses gives the required product identity on
$\Re(s)>1$. Maschke's theorem now gives induction on dimension. The zero
space contributes the constant one. Conversely, the fixed subspace of a
nontrivial irreducible action must vanish. Entire continuation for those
irreducible actions remains open.

- **Lean 4 Kernel Declarations:** `split_eulerFactor`, `entireFactors_of_split`, `entireFactors_zero`, `entireFactors_of_no_fixed`, `artin_iff_no_fixed`
- The [CI replay](../scripts/verify_achievements.py) checks the sign-twisted permutation representation of $S_3$ on the sign line and sum-zero plane for every cyclic inertia generator and every normalizing lift.

---

## Artin products over finite primes

For any finite-dimensional complex representation and any choice of its local Artin
factors, the reciprocal Euler product is holomorphic and nonzero when $\Re(s)>1$.
This includes ramified primes and the case where inertia has no fixed vectors.
Entire continuation for the nontrivial irreducible representations remains open.

The restricted Frobenius has finite order. Its characteristic roots have modulus one,
so a determinant in dimension at most $d$ satisfies
$|\det(1-zA)-1|\le (2^d-1)|z|$ for $|z|<1$.
The nonzero Dedekind zeta residue gives summability of the ideal weights in this
half-plane. Restricting to primes and taking $z=(N\mathfrak p)^{-s}$ proves
absolute convergence. For any $a>1$, the same argument gives the common
summable bound $(2^d-1)(N\mathfrak p)^{-a}$ on $\Re(s)>a$.
The forward products of entire local factors therefore converge locally uniformly.
Their nonzero limit has a holomorphic reciprocal. Taking $a$ between one and the
real part of each point covers the full half-plane.

- **Lean 4 Kernel Declarations:** `det_estimate_of_pow_eq_one`, `summable_prime_norm`, `summable_factor_sub_one`, `hasProd_artin`, `artin_hasProd_iff`, `factor_bound_on_halfPlane`, `differentiableOn_artinProduct`, `artin_condition_iff`
- The [convergence proof](../ArithmeticJets/ArtinProduct.lean) and [holomorphy proof](../ArithmeticJets/ArtinHolomorphic.lean) treat every representation. The [CI replay](../scripts/verify_achievements.py) checks permutation actions by exact rational arithmetic.

### Independence of the local factors

At every finite prime the [local determinant](../ArithmeticJets/ArtinUnique.lean)
is unique, including at ramified primes. A Galois element carrying one prime
above the base prime to another transports their inertia-fixed spaces. After
this transport, the two Frobenius lifts differ by inertia. Their restricted
operators are conjugate, so their determinants agree for all complex arguments.
For a fixed representation, it therefore suffices to continue any one chosen
Euler product to an entire function. This continuation remains open.

- **Lean 4 Kernel Declarations:** `transport_invariants`, `IsEulerFactor.unique`, `existsUnique_eulerFactor`, `artin_condition_iff_one`
- The [CI replay](../scripts/verify_achievements.py) checks transport of the two orbit sums for double-transposition inertia in the permutation representation of $S_4$, including lifts interchanging the orbits.

---

## Ramification Smith exponents, group-forgetting inverse reconstruction, and Plancherel Artin conductors

For any finite group $G$ equipped with an antitone subgroup filtration
$G \ge G_0 \ge G_1 \ge \cdots \ge G_L = \{1\}$ (`RamificationChain G`),
[RamificationSmithArtin.lean](../ArithmeticJets/RamificationSmithArtin.lean) constructs by
inductive coset interleaving an ordering $\sigma : \mathrm{Fin}\,|G| \simeq G$ satisfying
$\#\{j < k : \sigma(j)^{-1}\sigma(k) \in G_i\} = \lfloor k / [G : G_i]\rfloor$ for every
$0 \le i < L$ and $0 \le k < |G|$. In any such ordering, the ultrametric depth sum
$\sum_{j < k} \#\{i < L : \sigma(j)^{-1}\sigma(k) \in G_i\}$ equals the $k$-th ramification
Smith exponent $s_k = \sum_{i < L} \lfloor k / [G : G_i]\rfloor$. These Smith exponents satisfy
Hilbert's discriminant identity $2\sum_{k < |G|} s_k = |G|\sum_{i < L} (|G_i| - 1)$, the exact
step-difference formula $s_k - s_{k-1} = \#\{i < L : [G : G_i] \mid k\}$ for $k \ge 1$, and the
group-forgetting inverse reconstruction formula
$$|G_m| = 1 + \#\{1 \le k < |G| : m + 1 \le s_k - s_{k-1}\}$$
for every $m \in \mathbb{N}$ (recovering $|G_m| = 1$ for $m \ge L$). Over any commutative ring $R$,
every lower-triangular matrix whose column $j$ diagonal entry is $u_j \pi^{s_j}$ ($u_j \in R^\times$)
and whose strict lower-triangular column $j$ entries are divisible by $\pi^{s_j}$ admits a
lower-unitriangular left multiplier $E$ with $\det E = 1$ and `IsUnit E` such that
$E M = \mathrm{diag}(u_0 \pi^{s_0}, \ldots, u_{n-1}\pi^{s_{n-1}})$.

When each $G_i \le G$ is a normal subgroup, the $G_i$-fixed subspace $V^{G_i}$ of any
finite-dimensional $k$-representation $\rho : G \to \mathrm{GL}(V)$ is $G$-invariant. After
identifying `IsIrreducibleRep` with `IsSimpleModule (MonoidAlgebra k G) ρ.asModule`, every
irreducible representation satisfies $\dim_k V^{G_i} \in \{0, \dim_k V\}$, quantizing the normalized
local Artin conductor $a(\rho)/\dim_k V$ to the Herbrand upper-numbering slope
$\varphi(c(\rho)) = \sum_{i < c(\rho)} |G_i| / |G_0|$ at the conductor jump index
$c(\rho) = \#\{i < L : \rho|_{G_i} \ne \mathrm{id}\}$. Relative to a `PlancherelCatalog G k`
(packaging a finite index type of irreducible $k$-representations that satisfies the normal-quotient
dimension-square identity $\sum_{N \le \ker \rho_a} (\dim_k V_a)^2 = [G : N]$ for every normal
subgroup $N \le G$), the Plancherel cumulative mass at $\varphi(m)$ equals $1 / |G_m|$ for
$0 \le m \le L$, the jump atom mass at $\varphi(m)$ equals $1/|G_m| - 1/|G_{m-1}|$ for $1 \le m \le L$
(and $1/|G_0|$ at $\varphi(0) = 0$), and any two normal chains of equal ambient group order with
equal Smith exponents have identical Plancherel cumulative distribution and probability mass functions
across all $x \in \mathbb{Q}$, even when the chain lengths differ or the groups are non-isomorphic.
Constructively instantiating `PlancherelCatalog (DihedralGroup 4) ℂ` and
`PlancherelCatalog (QuaternionGroup 2) ℂ` (four one-dimensional Klein characters plus the faithful
two-dimensional complex representation in each case), the module proves
$\neg\,\mathrm{Nonempty}(\mathrm{DihedralGroup}\,4 \simeq^\ast \mathrm{QuaternionGroup}\,2)$ while
proving that their normal center filtrations share the exact Smith-exponent tuple
$[0, 1, 2, 3, 5, 6, 7, 8]$ and identical Plancherel conductor atoms
$\{0 \mapsto 1/8,\; 1 \mapsto 3/8,\; 5/4 \mapsto 1/2\}$.

- **Lean 4 Kernel Declarations:** `exists_cosetBalanced_ordering`, `smithExp_eq_ultrametric_sum`, `two_mul_sum_smithExp_eq_hilbert`, `smithExp_sub_pred_eq_card_dvd`, `card_sub_eq_inverse_smithExp`, `exists_unimodular_row_diag`, `exists_unimodular_newton_diag`, `fixedSubspace_invariant_of_normal`, `isIrreducibleRep_iff_isSimpleModule`, `irred_fixedSubspace_finrank_eq`, `artinConductor_div_dim_eq_herbrandSlope`, `plancherel_cdf_at_herbrandSlope`, `plancherel_pmf_at_herbrandSlope`, `plancherel_hilbert_mean`, `plancherel_dist_eq_of_smithExp_eq`, `not_nonempty_dihedral4_mulEquiv_quaternion2`, `d4_q8_isospectral_smith_and_plancherel`
- The standalone [verification suite](../scripts/verify_ramification_smith_artin.py) checks all 72 `#print axioms` entries in `scripts/AuditAxioms.lean` (`== 1` each), coset-balanced orderings and inverse $|G_m|$ reconstruction across 8 finite-group filtrations ($C_8$, $C_2^3$, $S_3$ full and partial inertia, $D_4$, $Q_8$ length 2 and padded length 3, and $S_4$), unimodular Newton matrix diagonalization over $\mathbb{Z}$, Wedderburn quotient completeness across all 19 normal subgroups of $D_4$, $Q_8$, $S_3$, and $S_4$, and $D_4$ vs $Q_8$ Plancherel agreement across 41 rational thresholds.

---


## Frobenius cycles and primes of an intermediate field

Let $L/K$ be a Galois extension of number fields, $M$ an intermediate field,
$G=\mathrm{Gal}(L/K)$ and $H=\mathrm{Gal}(L/M)$. Fix a prime $Q$ of $L$ above
a finite prime $v$ of $K$, with inertia group $I$ and decomposition group $D$.
The Frobenius cycles on the set of $I$-orbits in $G/H$ are in bijection with
the primes of $M$ above $v$. This holds even when $v$ ramifies or $M/K$ is not Galois.

[ArtinPrimes.lean](../ArithmeticJets/ArtinPrimes.lean) sends $gH$ to the contraction
of $g^{-1}Q$ to $M$. Transitivity on primes over the same base prime proves
surjectivity and identifies each fiber with a single $D$-orbit. On residue fields,
Frobenius generates the finite Galois group. Its lift therefore generates $D$ modulo
$I$, giving the cycle description. The comparison of cycle lengths with residue degrees
is a separate step.

- **Lean 4 Kernel Declarations:** `sameCycle_iff_decomposition`, `stabilizer_eq_inertia_mul_pow`, `IsFrobeniusAt.exists_inertia_mul_pow`, `under_inv_smul_eq_iff`, `primeOfCoset_mk`, `primeOfCoset_surjective`, `primeOfCoset_eq_iff`, `primeOfInertia_surjective`, `IsFrobeniusAt.prime_eq_iff`, `IsFrobeniusAt.cycleEquiv`
- The [CI replay](../scripts/verify_achievements.py) compares the cycles with $H$-orbits on $G/D$ for all eligible subgroups and lifts in $S_4$, giving 7,920 cases.

---

## Local Artin Euler factors

For a Galois extension of number fields and a complex representation of its Galois group, [ArtinFactors.lean](../ArithmeticJets/ArtinFactors.lean) shows that an arithmetic Frobenius at a prime above any finite place stabilizes that prime, hence normalizes inertia and acts on the inertia-fixed subspace. The determinant of $1 - z\,\mathrm{Frob}$ on this subspace is a local Euler factor at every finite place, ramified places included. This proves the local existence clause of the Artin holomorphy statement.

- **Lean 4 Kernel Declarations:** `map_inertiaInvariants`, `exists_eulerFactor`

---

## Exact Affine Errors at Two Selected Primes, Periodic Separation, and Ultrametric Extension

For distinct primes $p \ne r$, [TwoPrimeExactMinima.lean](../ArithmeticJets/TwoPrimeExactMinima.lean) formalizes Section 5 of `Jet-extensions.tex`, establishing exact minimax affine approximation thresholds $`E_c(D) = \inf_{s, t} \max_{0 \le x \le c} |D(x) - s x - t|`$ when pairwise divided-difference congruences are imposed only at $\{p, r\}$ with prescribed Wronskian $W(D) = c D(a) - a D(c)$:

1. **Slope-Forces-Period & General Two-Prime Capped Family (Lemma 5.2 & Proposition 5.3):** Generalizing the circle pigeonhole (`exists_mul_sub_round_le_inv`) to arbitrary modulus $r \ge 2$ over any linearly ordered field with `FloorRing`, `lemma52_slope_forces_period` proves that for any map $D : \mathbb{Z} \to \mathbb{Z}$ satisfying `IsCappedPrimeJetOn p e` and `IsCappedPrimeJetOn r d` on $[0, c]$ with $e, d \ge 1$, whenever $1 \le n$, $(n, r) = 1$, $n p^e + r^d \le c$, and residual width $w$ at slope $s$ satisfies $w / p^{e-1} + |p n s - K| < 1$, the tilted sequence $p n D(x) - K x$ is constant modulo $r^{d-1}$ across $[0, c]$. For $q = p^e$, $A = q / p$, $c = r^f$, $L = c / r$ ($e, f \ge 2$), and $a + B q = c$ with $a > 0$, $B \ge r$, $(a, p r) = 1$, and $`q > a r (2 + (r - 1)^2 q / c)`$, `prop53_exact_minimax` constructs the explicit residue witness $D(x) = (v x + A u(x)) / r$ ($D(0) = 0$, cap $e$ at $p$ and infinite cap at $r$ across $\mathbb{Z}$) and proves the matching universal lower bound $`\min_D E_c(D) = (r - 1) A / (2 r)`$ across all $D : \mathbb{Z} \to \mathbb{Z}$ with $D(0) = 0$, caps $(e, f)$ at $(p, r)$ on $[0, c]$, and $W(D) = A L$. Instantiating Proposition 5.3 yields both $11 \cdot 3^9 / 23 = 216513 / 23$ on $2 + 3^{10} \cdot 109 = 23^5$ (`deWeger_cap10_5_from_prop53`) and the infinite $3$-adic cubing family $`1 + B_e 3^e = 2^{2 \cdot 3^{e-1}}`$ (`padicValInt_cubingC_sub_one`, `cubing_family_exact_minimax`) with exact minimax error $3^{e-1} / 4$ for every $e \ge 2$.
2. **Two-Mixed-Differences Periodic Separation (Lemma 5.4):** Over any linearly ordered field $F$ (without requiring `FloorRing`), for prime-power steps $h \mid Q = p^{e_Q}$ of $p$ and $l \mid L = r^{e_L}$ of $r$ with $h + l + Q + L \le c$, `lemma54_periodic_separation` proves that any map on $[0, c]$ satisfying `IsCappedPrimeJetOn p e_Q` and `IsCappedPrimeJetOn r e_L` with $D(0) = 0$ whose residual width satisfies $`2 w < \min((h/p)(L/r), (Q/p)(l/r))`$ has vanishing mixed differences $\Delta_h \Delta_L D = 0$ and $\Delta_Q \Delta_l D = 0$, constant and hence zero $\Delta_h \Delta_l D$ by coprime bi-periodicity (`eq_const_of_coprime_periods_on_Icc`) and telescoping, and an exact rational decomposition $D(x) = \mu x + U(x) + V(x)$ on $\{0, \dots, c\}$ with $U$ of period $h$, $V$ of period $l$, $U(0) = V(0) = 0$, $p r \mu \in \mathbb{Z}$, $U(x) \in \frac{L}{p r}\mathbb{Z}$, and $V(x) \in \frac{Q}{p r}\mathbb{Z}$.
3. **Ultrametric CRT All-Integer Extension & Infinite-Cap Exact Minimum (Theorem 5.1):** Given any finite site set $A$ and selected prime set $P$, `extend_primeSet_to_Z` extends any $P$-compatible map on $A$ one integer at a time to all of $\mathbb{Z}$ via ultrametric nearest neighbors and the Chinese remainder theorem. Combining this global extension (`exists_global_deWeger_full_twoPrime_witness`, attaining $\pm 334748833 / 138$ at $x = 48$ and $x = 23$) with Lemma 5.4 at $(Q, L, h, l) = (3^{14}, 23^4, 3^8, 23^2)$, the Diophantine classification $109 u' + 81 v = 1 \iff (u', v) = (-26 + 81 k, 35 - 109 k)$ (`deWeger_det_solutions_iff`), and the affine-invariant chord certificate at $(505197, 2965574, 3975966)$ establishes the unconditional exact minimum $334748833 / 138$ (`deWeger_full_twoPrime_universal_lower_bound`, `theorem51_deWeger_two_prime_exact_minima`).

- **Lean 4 Kernel Declarations:** `IsCappedPrimeJet`, `IsFullPrimeJet`, `isCappedPrimeJet_iff_padicValInt`, `isFullPrimeJet_iff_padicValInt`, `isFullPrimeJetOn_Icc_iff_capped`, `hasResidualWidthOn_iff_exists_affineError`, `exists_mul_sub_round_le_inv`, `lemma52_slope_forces_period`, `prop53Witness`, `prop53_universal_lower_bound`, `prop53_exact_minimax`, `deWeger_cap10_5_from_prop53`, `four_pow_three_pow_sub_one_exact`, `padicValInt_cubingC_sub_one`, `cubing_family_exact_minimax`, `fwdStep`, `eq_const_of_coprime_periods_on_Icc`, `lemma54_periodic_separation`, `lemma54_periodic_separation_of_affine_error`, `extend_primeSet_to_Z`, `exists_global_deWeger_full_twoPrime_witness`, `deWeger_det_solutions_iff`, `deWeger_cap14_5_universal_lower_bound`, `deWeger_full_twoPrime_universal_lower_bound`, `theorem51_deWeger_two_prime_exact_minima`
- The standalone [verification suite](../scripts/verify_two_prime_exact_minima.py) checks the $r$-bin circle pigeonhole, Lemma 5.2 on a concrete $\{7, 5\}$-capped jet on $[0, 80]$, Proposition 5.3 across multiple two-prime triples (including the cubing witness and minimax error on $e = 2, 3$, valuation on $e = 1 \dots 5$, and size hypothesis on $e = 2 \dots 5$), Lemma 5.4 periodic separation reconstruction on $[0, 185]$ and a non-separated example above the threshold, ultrametric CRT extension beyond $[0, 23^5]$ to $4 \cdot 3^{15}$ and $23^6$, and `AuditAxioms.lean` coverage.

---

## Artin factors of permutation representations

Let $X$ be a finite Galois set and $I$ the inertia group at a prime above a finite
place. For the permutation representation on complex functions on $X$, every local
factor in the supplied Artin statement has the form

$$
P(z)=\prod_C (1-z^{|C|}),
$$

where $C$ ranges over the cycles of arithmetic Frobenius on the set of $I$-orbits
in $X$. Each fixed orbit contributes $1-z$. The empty set gives the constant one.
This includes ramified places. Identifying the cycles with primes of an intermediate
field is a separate arithmetic step.

[The determinant proof](../ArithmeticJets/ArtinCycles.lean) splits the matrix into
blocks using any labels that distinguish exactly the cycles. On a nonsingleton cycle,
a nonzero term in the determinant expansion must use either every diagonal entry or
every cyclic shift. [The application](../ArithmeticJets/ArtinOrbits.lean) identifies
invariant functions with functions on the orbit set and transports the given
Frobenius restriction along this equivalence.

- **Lean 4 Kernel Declarations:** `det_single`, `det_by_orbits`, `det_perm_action`, `det_cycle_product`, `det_orbit_action`, `IsEulerFactor.permutation`
- The [CI replay](../scripts/verify_achievements.py) compares restricted determinants with cycle products for every cyclic inertia generator and normalizing permutation on up to five letters.

---

## Three-site `Ext^1` jet obstructions, sub-quadratic local domains, and `depth R >= 2` interpolation

Section 3 of `Jet-extensions` characterizes when pairwise difference congruences force polynomial interpolation over Noetherian local integral domains in [DepthTwoInterpolation.lean](../ArithmeticJets/DepthTwoInterpolation.lean):

1. **Three-Site Fractional-Colon / `Hom` Obstruction Module (Proposition 3.1):** Over any integral domain $R$ with nonzero $a, b, a + b$, the quotient of compatible pairs `(u, v)` ($a \mid u$, $(a + b) \mid v$, $b \mid (v - u)$) modulo quadratic Newton evaluations $(as, (a + b)s + (a + b)bw)$ is canonically $R$-linearly isomorphic via $`(u, v) \mapsto ((a + b)u - av) / (ab(a + b))`$ modulo $R$ to $(R : (a, b)) / R$ (`compatQuotEquivColonQuot`). Identifying $`\mathrm{Hom}_R((a, b), R) \simeq (R : (a, b))`$ via $h \mapsto h(a)/a$ (`homPairEquivColon`) maps the restriction of $`\mathrm{Hom}_R(R, R)`$ onto $R$ (`map_homPairEquivColon_range_restrict`), giving the connecting-map cokernel isomorphism `compatQuotEquivExtOneCokernel` and vanishing (`Subsingleton`) if and only if multiplication by $a$ is injective on $R / bR$ (`subsingleton_compatQuot_iff`, `subsingleton_extOneCokernel_iff`).
2. **Sub-Quadratic Noetherian Local Domain Counterexample $`R = (\mathbb{Q} + (X, Y)^2)_{(X, Y)^2}`$ (Proposition 3.2):** The $\mathbb{Q}$-subalgebra of $\mathbb{Q}[X, Y]$ with vanishing degree $1$ coefficients is generated by the seven monomials of degrees $2$ and $3$ (`subQuadSubalgebra_eq_adjoin`), hence Noetherian. Localizing at the origin maximal ideal yields a positive-dimensional Noetherian local domain `SubQuadLocalRing` of Mathlib $\mathrm{Ext}$-depth $< 2$ (`localRingDepth_subQuadLocalRing_lt_two`) with $X \notin R$ (`varX_notMem_range_subQuadToFrac`) and $X \mathfrak{m} \subseteq R$ (`exists_subQuadLocal_eq_varX_mul`). Inside $R$, the elements $a = X^2$, $b = Y^2$, and $c = X^2 + Y^2$ share no common nonunit divisors in pairs (`subQuad_pairwise_isRelPrime`), yet the piecewise congruence-preserving jet $D(t) = Xt^2$ ($t \in \mathfrak{m}$), $0$ ($t \notin \mathfrak{m}$) satisfies `IsJet id` (`subQuadJet_isJet`) while $abc \nmid (c D(a) - a D(c)) = -abc X$ (`subQuad_not_abc_dvd_wronskian`, `subQuad_not_poly_interpolable`).
3. **Noetherian Local Domain $\mathrm{depth}\, R \ge 2$ Multivariate Interpolation & Exceptional Prime Removal (Theorem 3.3 & Corollary 3.4):** For any positive-dimensional Noetherian local domain $(R, \mathfrak{m})$ ($\mathfrak{m} \ne 0$), `depth_two_interpolation_equivalences` proves the equivalence of:
   - Mathlib $\mathrm{Ext}$-depth `2 <= IsLocalRing.depth (ModuleCat.of R R)` (`two_le_localRingDepth_iff_hasDepthAtLeastTwo`), elementary colon depth `HasDepthAtLeastTwo R`, and existence of a length $2$ `RingTheory.Sequence.IsRegular` sequence in $\mathfrak{m}$ (`hasDepthAtLeastTwo_iff_hasRegularSequenceTwo`, `hasRegularSequenceTwo_iff_exists_isRegular_pair`);
   - Finite-subset polynomial interpolation (`IsLocallyMvPolynomial`) by `MvPolynomial (Fin r) R` for every congruence-preserving map $R^r \to R$ in every finite arity $r \in \mathbb{N}$ (`hasDepthAtLeastTwo_imp_locallyMvPolynomial`), proved by establishing integrality of all rectangular-grid mixed divided differences (`mixedDivDiff_mem_range_of_hasDepthAtLeastTwo`) via associated-prime avoidance, perturbations modulo $\mathfrak{m}^\ell$, and Krull intersection (`dvd_of_eventually_mod_maximalIdeal_pow`), followed by inductive Tensor Newton grid interpolation (`exists_mvPolynomial_on_grid_of_subgrid_integral`);
   - Universal unary three-site Wronskian divisibility $ab(a + b) \mid ((a + b) D(a) - a D(a + b))$ for every `IsJet id` map $D : R \to R$ (`locallyMvPolynomial_imp_unaryThreeSiteWronskianLaw`, `unaryThreeSiteWronskianLaw_imp_hasDepthAtLeastTwo`).
   Furthermore, excluding any finite set of nonmaximal prime ideals from the allowed coordinate differences in separate-coordinate divisibility tests leaves the class of congruence-preserving maps unchanged without any continuity assumption (`isCoordCongruencePreserving_of_away_from_primes`, `isMultivariateCongruencePreserving_of_away_from_primes`, `isLocallyMvPolynomial_of_away_from_primes_and_depth_two`).

- **Lean 4 Kernel Declarations:** `CompatTriple`, `PolyTriple`, `ColonSubmodule`, `PrincipalColonSubmodule`, `compatQuotEquivColonQuot`, `homPairEquivColon`, `extOneCokernelEquivColonQuot`, `compatQuotEquivExtOneCokernel`, `subsingleton_compatQuot_iff`, `subsingleton_extOneCokernel_iff`, `SubQuadSubalgebra`, `subQuadSubalgebra_eq_adjoin`, `SubQuadLocalRing`, `varX_notMem_range_subQuadToFrac`, `exists_subQuadLocal_eq_varX_mul`, `subQuad_pairwise_isRelPrime`, `subQuadJet`, `subQuadJet_isJet`, `subQuad_wronskian_eq_neg_abc_mul_X`, `subQuad_not_abc_dvd_wronskian`, `subQuad_not_poly_interpolable`, `HasDepthAtLeastTwo`, `HasRegularSequenceTwo`, `hasDepthAtLeastTwo_iff_hasRegularSequenceTwo`, `two_le_localRingDepth_iff_hasDepthAtLeastTwo`, `localRingDepth_subQuadLocalRing_lt_two`, `isMultivariateCongruencePreserving_iff_isCoordCongruencePreserving`, `mixedDivDiff_mul_sub_eq_sub_erase`, `mixedDivDiff_mem_range_of_hasDepthAtLeastTwo`, `hasDepthAtLeastTwo_imp_locallyMvPolynomial`, `depth_two_interpolation_equivalences`, `isCoordCongruencePreserving_of_away_from_primes`, `isLocallyMvPolynomial_of_away_from_primes_and_depth_two`
- The [standalone replay](../scripts/verify_depth_two_interpolation.py) verifies the $\mathbb{Q}[t^2, t^3]$ fractional-colon obstruction, the $7$-generator span and Wronskian failure on $`(\mathbb{Q} + (X, Y)^2)_{(X, Y)^2}`$, rectangular-grid divided-difference recursions and perturbation congruences modulo $(X, Y)^\ell$ in arities $r = 2, 3$, sharpness of $`\ell_0 = 2`$ prime avoidance when excluding $(X) \cup (Y) \cup (X - Y)$, and $100\%$ `#print axioms` coverage.

---

## Quadratic polynomials on the full integer lattice

For every rational polynomial $f(x,y)$ of total degree at most two, the [integer-lattice theorem](../ArithmeticJets/FueterIntegerQuadratics.lean) proves both of the following claims.

- The image of $\mathbb{Z}^2$ under $f$ cannot equal the nonnegative integers.
- Two distinct integer pairs have the same value of $f$. In particular, $f$ cannot give a bijection from $\mathbb{Z}^2$ to $\mathbb{Z}$.

These are the degree-two restrictions of NotOntoNat and NoIntPairing in the Fueter–Pólya problem. Higher degrees remain open here. The domain includes negative coordinates, so the results are compatible with the Cantor pairings on the first quadrant.

Clear denominators and write $Q=Ax^2+Bxy+Cy^2+Dx+Ey+F$. Opposite lattice points perpendicular to $(D,E)$ give the collision. For the image claim, suppose $Q$ is nonnegative everywhere. Unless it is constant, one can arrange $A>0$ by exchanging coordinates. Restricting to $(-Bt,2At)$ gives $AKt^2+Jt+F$ with $K=4AC-B^2$ and $J=2AE-BD$. Thus $K\ge0$ and $K=0$ forces $J=0$. In the positive case,

$$
4AKQ+J^2+K(D^2-4AF)=(Ky+J)^2+K(2Ax+By+D)^2.
$$

In the rank-one case $4AQ+D^2-4AF$ is a square. Either way, covering all nonnegative multiples of a positive integer would make a form $u^2+Tv^2$ with integral $T>0$ represent an entire progression $Ln+b$ of positive integral step. Choose a prime $p$ congruent to three modulo four dividing $4L^2T-1$. Then $p$ does not divide $L$, and $T$ is a nonzero square modulo $p$. Every represented multiple of $p$ must be divisible by $p^2$. Two progression terms at indices $n$ and $n+p$ can both be divisible by $p$, but their difference $Lp$ rules out divisibility of both by $p^2$.

- **Lean 4 Kernel Declarations:** `anisotropic_prime`, `anisotropic_square_dvd`, `missing_norm_progression`, `nonneg_quad_coeff`, `positive_lead_misses`, `nonnegative_quadratic_misses`, `integer_quad_collision`, `integer_quadratic_form`, `integer_quad_not_onto_nat`, `integer_quad_no_pairing`
- The function `verify_integer_quadratics` tests the prime construction, missing progression terms, both square identities and opposite-point collisions.

---

## Missing rational values for a diagonal leading form

For any prime $p$, degree $n\ge 3$, and rational polynomial $F$ of total degree less than $n$, the polynomial

$$
x^n+p y^n+F(x,y)
$$

misses rational values with arbitrarily negative $p$-adic valuation. In particular no such polynomial is a bijection from rational pairs to the rationals. This includes the proposed injective family with $p=3$ and $F=0$. The argument leaves its injectivity and the general no-bijection assertion open.

The [valuation proof](../ArithmeticJets/FueterValues.lean) bounds the lower terms using the minimum $C$ of zero and the valuations of the nonzero coefficients of $F$. For a negative minimum input valuation $m$ among nonzero coordinates, a nonzero perturbation has valuation at least $C+(n-1)m$. The nonzero leading terms have distinct valuation classes $0$ and $1$ modulo $n$, so their sum has valuation at most $1+nm$. If $m<C-1$ the leading form determines the valuation. Otherwise the entire nonzero output has valuation at least $n(C-1)$, including when both inputs are integral at $p$. Hence all sufficiently large $k$ give missing values $p^{-(nk+1)}$.

- **Lean 4 Kernel Declarations:** `inverse_class_gap`, `missing_class_below`, `padic_sum_lower_bound`, `eval_padic_lower_bound`, `diagonal_valuation`, `diagonal_eq_zero_iff`, `diagonal_lower`, `diagonal_upper`, `leading_valuation_classes`, `diagonal_not_surjective`, `diagonal_not_pairing`
- The function `verify_fueter_values` checks both valuation regions, the zero coordinates and the omitted class for three primes and four degrees using exact fractions.

---

## How divisibility by three constrains a collision

Consider a primitive integer solution of $a^n-c^n=3(d^n-b^n)$ with odd $n$, distinct input pairs and largest absolute coordinate $H$. Write $v=v_3(n)$. Odd powers preserve every residue class modulo three, so $a$ and $c$ agree modulo three. [FueterThree.lean](../ArithmeticJets/FueterThree.lean) gives three cases.

- If $3^k$ divides both $a$ and $c$, with $k\ge 1$, then $3^{kn-1-v}$ divides $d-b$.
- If $3^k$ divides both $b$ and $d$, with $k\ge 1$, then $3^{kn+1-v}$ divides $a-c$.
- Otherwise $v_3(a-c)=1+v_3(d-b)$, even when three divides the exponent.

In the first two cases, primitivity prevents the other pair from sharing a factor of three. Lifting the exponent on that pair removes exactly $v$ powers from the divisibility bound. Since both differences are nonzero and have absolute value at most $2H$, these cases require $3^{n-1-v}\le 2H$. This strengthens the size obstruction on those residue classes. It leaves large solutions and the third case open.

- **Lean 4 Kernel Declarations:** `odd_pow_mod_three`, `three_dvd_pow_gap`, `three_gap_descent`, `first_pair_descent`, `second_pair_descent`, `three_collision_size`, `three_gap_shift`
- The verification suite checks all three cases on primitive cubic collisions and tests the lifting identity for several odd exponents.

---

## Weighted degrees on the full integer lattice

Let $f$ be a polynomial over the rationals that is nonnegative on every integer input. Assign each variable a nonnegative integer weight $w_i$. The [weighted-degree theorem](../ArithmeticJets/FueterWeightedDegrees.lean) says that the maximum of $\sum_i w_i m_i$ over exponent vectors $m$ in the support is even, with degree zero for the zero polynomial. The sum of the terms attaining that maximum is itself nonnegative on every integer input. If a single monomial attains the maximum, its coefficient is positive and each of its exponents is even.

To see this, substitute $x_i t^{w_i}$ and group the terms of largest degree in $t$. Their coefficient is the highest weighted part evaluated at $x$. A negative coefficient would dominate the lower terms at a sufficiently large positive integer $t$. The integral grid detects every nonzero polynomial, so some direction gives a nonzero leading coefficient. Replacing $t$ by $-t$ then forces even degree. For a unique leading monomial, changing one coordinate sign at a time gives parity in that coordinate. The proof allows zero weights and ties at the maximum.

In particular, a binary polynomial whose image on $\mathbb{Z}^2$ is exactly $\mathbb{N}$ must have even total degree and even degree in each variable. Other weights give stronger tests. For example $x^6+x^5y^2+y^8$ passes those three tests, but weights $(3,2)$ give degree $19$. An odd weighted degree forces values above and below every rational bound. These conditions leave the general natural-number range question open.

- **Lean 4 Kernel Declarations:** `leading_sum_nonneg`, `weighted_ray_eval`, `weighted_part_eval`, `weighted_top_nonzero`, `weighted_top_nonneg`, `lattice_weighted_even`, `weighted_degree_of_support`, `odd_weighted_unbounded`, `natural_range_degrees`, `exposed_coeff_even`
- The function `verify_weighted_degrees` checks the substitution and leading terms on signed inputs, including ties, zero weights and the degree-19 example.

---

## Degree on every rational line

If a polynomial $F$ is injective on $\mathbb{Q}^2$, its restriction $F(a+ut,b+vt)$ has degree at least three for every rational direction $(u,v)\ne(0,0)$ and every rational base point. In particular, a polynomial bijection must have total degree at least three. The line test also excludes some higher-degree polynomials. For example, $x^5-y^5+y^2$ restricts to $t^2$ on the diagonal.

The [curve argument](../ArithmeticJets/FueterLines.lean) works on any injectively parametrized proper subset with polynomial restriction. A quadratic takes equal values at opposite offsets from its vertex. An injective restriction of degree at most two must therefore be affine with nonzero slope. It takes every rational value, including the value of a point outside the subset, contradicting injectivity.

Thus it suffices to prove the no-bijection assertion for polynomials passing every line test. This remaining case of the supplied rational pairing problem is open.

- **Lean 4 Kernel Declarations:** `low_degree_surjective`, `proper_curve_degree`, `line_injective_not_surjective`, `line_eval`, `line_degree_le`, `line_degree_ge`, `pairing_degree_ge`, `no_pairing_iff_line_test`
- The function `verify_fueter_lines` checks rational reflection and affine collisions, including degree drops along a diagonal.

### Rational cubic obstruction

Every polynomial injection from $\mathbb{Q}^2$ to $\mathbb{Q}$ has total degree at least four. The [proof for cubics](../ArithmeticJets/FueterRationalCubics.lean) also rules out forms such as $x^3+3y^3$ whose degree stays three on every rational line.

Suppose a polynomial of degree at most three is injective. At any rational base point write its translated polynomial as a constant plus the linear, quadratic and cubic forms $L,Q,P$. The line test gives $P(v)\ne 0$ in every nonzero rational direction. Choose such a $v$ with $L(v)=0$. Comparing the base point with the line in direction $v$ forces $Q(v)=0$, since otherwise the parameter $-Q(v)/P(v)$ gives a collision.

Now compare directions $tw+v$ and $tw$ at a common parameter $s$. Their value difference is

$$
s^2 t B(w,v)+s^3(P(tw+v)-P(tw)),
\qquad B(w,v)=Q(w+v)-Q(w)-Q(v).
$$

If $B(w,v)\ne 0$, injectivity forces the cubic difference to vanish at $t=1,-1,2$. It has degree at most two in $t$, yet its constant term is $P(v)\ne 0$. Thus $v$ belongs to the kernel of the Hessian at the base point, and the Hessian determinant vanishes everywhere.

Write $P(x,y)=ax^3+bx^2y+cxy^2+dy^3$. Second differences of the determinant give $3ac=b^2$ and $9ad=bc$. If $a=0$, then $P(1,0)=0$. Otherwise $P(-b,3a)=0$. Either direction contradicts the line test. This reduces the rational no-pairing clause of `FueterPolyaConjecture` to total degree at least four. The higher-degree case remains open.

- **Lean 4 Kernel Declarations:** `cubic_expansion`, `cubic_top_ne`, `cubic_det_direction`, `ray_coeff_dichotomy`, `cubic_tangent_kernel`, `cubic_hessian_zero`, `cubic_not_injective`, `rational_injection_degree`, `no_pairing_iff_degree_four`
- The function `verify_rational_cubics` constructs distinct rational inputs of equal value for all 19,683 choices of the nine nonconstant coefficients in $\{-1,0,1\}$ with constant term seven. It checks each equality by exact substitution.

---

## Theory Roadmap: Hankel rigidity (§4)

- **Context:** Finite polynomial rigidity on $\{0, \ldots, N\}$ reduces to the vanishing of $\Delta^r f$ on an overlap window, and periodicity modulo $p$ forces that vanishing modulo every good prime $p \nmid B(1)$.
- **Theorem:** In [`ArithmeticJets/HankelRigidity.lean`](../ArithmeticJets/HankelRigidity.lean), $\Delta^r f = 0$ on $\{x : x + r \le N\}$ if and only if $f$ agrees on $\{0, \ldots, N\}$ with its Newton polynomial of degree $< r$. Whenever $Q(E) f = 0$ with $Q = (X - 1)^r B \in \mathbb{Z}[X]$ and $p \mid (f(y + p^k) - f(y))$ with $p \nmid B(1)$, monic-reduced Bézout lifting proves $p \mid \Delta^r f(x)$ under the sufficient overlap condition $x + r + \deg B + p^k \le N + 1$ (and across all $x + r \le N$ via periodic extension modulo $p$ whenever $r + \deg B + p^k \le N + 1$), and $p$ divides every contiguous $(r+1)\times(r+1)$ Hankel minor supported there; combining primes $S$ with $\lvert \Delta^r f \rvert < \prod_{p \in S} p$ on $\{0, \ldots, N'\}$ forces polynomiality of degree $< r$ on $\{0, \ldots, N'\}$. At the rational parameter $`s_0 = \frac{1056}{1369}`$ (where $`1 - \frac{s_0}{2} = (\frac{29}{37})^2`$), the $2\times 2$ split-block matrix recurrence objective satisfies $`\Phi_{\mathrm{mat}}(s_0) > 0.483213 > \frac{\sqrt{2}}{3}`$. *(Open: coupling with centered Jensen bounds and projected $2\times 2$ covolume estimates for the full finite rigidity theorem at constant $0.4832$.)*
- **Lean 4 Kernel Declarations:** `newton_forward_expansion`, `finite_poly_iff`, `period_collapse`, `period_collapse_full_window`, `hankel_minor_dvd`, `crt_rigidity`, `lambda_mat_two_gt`
- **Executable CI Verification:** [`scripts/verify_hankel_and_theta.py`](../scripts/verify_hankel_and_theta.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Theory Roadmap: Minkowski theta profiles (§6.1)

- **Theorem:** In [`ArithmeticJets/MinkowskiTheta.lean`](../ArithmeticJets/MinkowskiTheta.lean), two finite Gaussian profiles $`\sum_{\ell \in S} w(\ell) e^{-\pi t \ell}`$ with nonzero weights that agree for all sufficiently large $`t \ge T_0`$ have identical squared-length supports and weights; distinct spectra differ for all $t$ above an explicit real cutoff $`T_{\mathrm{sep}}`$ (illustrated on $\{1, \sqrt{2}\}$ vs. $\{1, \sqrt{3}\}$). Under $G \mapsto G U$ with $`U \in \mathrm{GL}_n(\mathbb{Z})`$, Euclidean squared-length shells and truncated Gaussian sums are invariant (contrasting with the $10\times$ $\ell^\infty$ jump in $\mathbb{Q}(\sqrt{101})$), the cumulative norm-product Arakelov covolume step $`\frac{1}{n}\log(C_j / C_{j-1})`$ equals the Bost–Harder–Narasimhan log-transition height $\log T_j$ identically, and the single-modulus ratio records the explicit $-\frac{1}{n}\log M_{j-1}$ shift.
- **Lean 4 Kernel Declarations:** `thetaProfile_ne_zero_of_nonempty`, `theta_profile_unique`, `theta_eventually_ne_of_ne`, `theta_separation_witness`, `sq_length_spectrum_gl_invariant`, `trunc_theta_gl_invariant`, `arakelov_theta_covolume_step`, `arakelov_cumul_covolume_step`
- **Executable CI Verification:** [`scripts/verify_hankel_and_theta.py`](../scripts/verify_hankel_and_theta.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

### Equal Dedekind zeta functions and strict theta separation

For $K=\mathbb Q(\sqrt[8]{-6})$ and $L=\mathbb Q(\sqrt[8]{-96})$, use the positive form $B_F(x)=\sum_{\sigma:F\to\mathbb C}|\sigma x|^2$ with both embeddings of every complex pair. Put $\Theta_F(t)=\sum_{x\in\mathcal O_F}\exp(-\pi t B_F(x))$. The theorem [`exists_octic_separation`](../ArithmeticJets/OcticSeparation.lean) constructs both fields and proves

$$
\zeta_K=\zeta_L,\qquad \Theta_K(t)>\Theta_L(t)\quad(t>0).
$$

The fields are nonisomorphic. The squared length $8\sqrt[4]{6}$ occurs in $K$ and is absent from $L$ (`octic_shell`). The metric here is the positive Minkowski form, which differs from the indefinite algebraic trace pairing.

- **Arithmetic.** Each rational automorphism of the complex numbers fixes a scaling matching the two permutation actions individually (`octic_gassmann`). Independently, `octic_above` matches prime ideals of equal norm over every prime. Reindexing the Euler products and applying uniqueness of Dirichlet series gives `octic_zeta`.
- **Maximal orders.** Write $\alpha^8=-6$ and $\beta^8=-96$. The integral bases are $\alpha^j$ and $\beta^j/2^{\lfloor5j/8\rfloor}$ for $0\le j<8$. Eisenstein saturation applied to $\beta$ and $\beta^5/8$ yields coprime denominator bounds (`left_span`, `axis_span`).
- **Analysis.** Rotation of the embeddings proves orthogonality (`gram_off`). For $r=\sqrt[4]{6}$ the squared weights in $K$ are $8r^j$. The second lattice replaces each pair $(a,6a)$ at indices $(1,5)$ and $(3,7)$ by $(2a,3a)$. The strict Jacobi inequality `theta_pair` and the convergent product formula `gaussian_hasSum` give `radical_lattice_strict` and `octic_strict`.
- **Scope.** The [research note](RadicalTheta.pdf) ([source](RadicalTheta.tex)) proves the extension to degrees divisible by eight with the stated ramification condition and treats the exterior powers. Lean covers the explicit octics and the general diagonal lattice comparison. [Exact finite checks](../scripts/verify_octic_separation.py) run through [the achievement suite](../scripts/verify_achievements.py).

---

## A necessary real zero at infinity for integer lattice ranges

Suppose a rational polynomial $f(x,y)$ of total degree $d \ge 3$ takes every natural number as a value on $\mathbb Z^2$. Its highest homogeneous component $H$ must vanish at some real point $(u,v)$ with $\max(|u|,|v|)=1$. Consequently, if $H$ has no such zero, the range cannot equal the natural numbers and the map cannot be a bijection onto the integers. This proves both integer-lattice exclusions from Fueter–Pólya for this class of polynomials. Forms with real zeros remain outside this criterion.

The [Lean proof](../ArithmeticJets/FueterInfinity.lean) chooses one preimage of each integer from $0$ through $(2B+1)^2$. The square of radius $B$ has only $(2B+1)^2$ lattice points, so some chosen pair has radius $R \ge B+1$. Its value divided by $R^d$ lies between zero and $4/R$. Homogenizing and rescaling gives a point on the unit square boundary with third coordinate $1/R$. Compactness then forces a zero at third coordinate zero, where the homogenization equals $H$.

For example, the leading form $x^4+y^4$ is at least one on that boundary. In contrast, $x^4-y^4+x$ takes every natural value on the diagonal and its leading form vanishes at $(1,1)$. The theorem requires neither injectivity nor a sign condition on all values.

- **Lean 4 Kernel Declarations:** `outside_lattice_box`, `compact_boundary_zero`, `scaledForm_eval`, `scaledForm_continuous`, `scaledForm_zero`, `scaled_small`, `leading_zero_of_covers_nat`, `leading_nonzero_excludes_ranges`
- The function `verify_fueter_infinity` checks the lattice counts, normalized values and both quartic examples using exact fractions.

---

## Rational collisions of odd powers

For odd $n \ge 3$, consider $a^n+3b^n=c^n+3d^n$ over $\mathbb{Q}$. A collision of distinct inputs is exactly a solution with no vanishing two-term subsum after moving all terms to the left. Indeed, odd powers are injective, and a nonzero mixed cancellation would make $3$ a rational $n$-th power.

[FueterCollisions.lean](../ArithmeticJets/FueterCollisions.lean) clears a common denominator and divides out the gcd. The largest absolute coordinate $H$ of this primitive representative is its multiplicative projective height. The initial comparison of the two power differences gives $H^n \le 7(H-1)^n$. The [sharper bound](../ArithmeticJets/FueterLogFour.lean) holds for every odd $n\ge 3$, including composite exponents.

$$
n < H\log 4.
$$

If $b$ or $d$ attains $H$, its coefficient gives $H^n\le 3(H-1)^n$. Otherwise $3\mid a-c$, so the absolute first power difference is at least $H^n-(H-2)^n$. Unless both $|b|$ and $|d|$ equal $H-1$, their power difference is at most $(H-1)^n+(H-2)^n$. Hence

$$
H^n \le 3(H-1)^n+4(H-2)^n.
$$

Since $H(H-2)<(H-1)^2$, this implies $H^n<4(H-1)^n$. Taking logarithms gives the strict bound above. In the tied case $d=-b$, and $a,c$ have the same parity. If both were even, then $b$ would be odd and $4$ would divide $6b^n$. Thus $a,c$ are odd and $b$ is even. Lifting at two gives $2^n\mid a-c$, so $H\ge 2^{n-1}\ge n$.

At the exact sixfold tower threshold in `FueterPolyaExplicit`, it now suffices to prove $H\log 4\le n$ for every off-line solution. That upper bound remains open. The function `verify_fueter_collisions` checks the new inequalities on the signed grid, including primitive cubic collisions. It also checks all 3,721 inputs in $[-30,30]^2$ at exponents 43, 45 and 61.

- **Lean 4 Kernel Declarations:** `power_gap`, `collision_gap`, `exponent_le_log`, `collision_size`, `injective_iff_no_offLines`, `primitive_coordinates`, `offLines_integer_collision`, `offLines_height`, `statement_iff_height_bound`, `second_dominates_four`, `two_step_gap`, `untied_span`, `three_step_four`, `gap_log_four`, `tied_second_large`, `first_untied_four`, `collision_log_four`, `offLines_log_four`, `injective_iff_log_four`, `statement_iff_log_four`

### Finite test conditional on the four-term height bound

[FueterSearch.lean](../ArithmeticJets/FueterSearch.lean) assumes the supplied `FourTermEquation.Statement`. With coefficients $(1,3,-1,-3)$ over $\mathbb{Q}$ its right-hand side is a fixed real number $C$. An exceptional exponent satisfies $n\log(n/2)<n\log H\le C$. Thus for odd $n\ge 7$ with $n\ge\lceil C\rceil$, injectivity follows from that hypothesis.

For a threshold $B\ge 7$, set $R=\lceil\exp(C/B)\rceil$ and $T=\lceil C\rceil$, using natural-number ceilings. Only odd exponents $B\le n<\min(2R,T)$ and integer quadruples in $[-R,R]^4$ need testing. For each equality of the two power sums, the test asks whether the first coordinates agree. Oddness then gives equality of the second coordinates. The reverse implication uses the primitive representative of a rational collision.

The theorem `explicit_iff_box` retains the sixfold tower at 421. The four-term hypothesis remains unproved. Lean treats the real ceilings symbolically. The finite test has not been evaluated at these constants, and the bound gives no practical runtime guarantee.

- **Lean 4 Kernel Declarations:** `height_budget`, `exponent_budget`, `exponent_lt_ceiling`, `eventual_injectivity`, `height_le_radius`, `injective_iff_box`, `explicit_iff_box`

### Testing two sets of power differences

For odd $n\ge 3$ and an integer radius $R\ge 0$, form the [finite set](../ArithmeticJets/FueterDifferenceSearch.lean)

$$
D_n(R)=\{x^n-y^n:1\le x\le R,\ -x\le y<x,\ x,y\in\mathbb{Z}\}.
$$

Every positive difference in the signed box occurs here. When $x+y<0$, replace $(x,y)$ by $(-y,-x)$. The difference stays fixed and the new pair belongs to the displayed triangle. This leaves $R(R+1)$ candidate pairs before removing repetitions.

The map $a^n+3b^n$ separates the signed box exactly when $D_n(R)$ and $3D_n(R)$ are disjoint. A collision can be oriented so $a>c$ and then $d>b$, giving a common element. Conversely two witnesses for a common element give such a collision. For example, $D_3(3)$ contains $9$ and $27$, giving $3^3+3(-1)^3=0^3+3(2^3)$. Testing all radii characterizes rational injectivity unconditionally, by clearing a common denominator.

Under the same four-term hypothesis, take $B\ge 7$ and $T=\lceil C\rceil$. For each odd $B\le n<T$ with all proper divisors below $B$, use the individual radius $R_n=\lceil\exp(C/n)\rceil$. Test only when $n<2R_n$. The reduction to minimal exponents uses rational injectivity before restricting the coordinates. The original sixfold tower at 421 is retained. Neither the four-term estimate nor success of this finite search at the stated constants is proved here.

- **Lean 4 Kernel Declarations:** `offLines_integer_collision`, `mem_positiveGaps`, `positiveGaps_card_le`, `gapTest_iff`, `exceptional_box_failure`, `separates_gapTest`, `exceptional_not_gapTest`, `separates_iff_gapTests`, `injective_iff_differenceSearch`, `explicit_iff_differenceSearch`
- The function `verify_difference_search` compares both sets with all signed differences and full images on 315 grids, checks the cubic obstruction and tests the exponent cutoffs.

---

## Zero-Loss Effective Mordell, Uniform Mordell Count, and Uniform Bombieri–Lang Deductions

In [MordellAndLangDeductions.lean](../ArithmeticJets/MordellAndLangDeductions.lean), exact zero-loss deductions are proved across five Diophantine specifications (`EffectiveMordell`, `MordellPlaneCurves`, `UniformMordellCount`, `UniformMordellCountSharp`, and `UniformBombieriLang`), while leaving the underlying open height, rational-point, and general-type conjectures themselves open:

- **Plane-Curve Effective Mordell Deductions (`effectiveMordell_imp_joint_and_planeCurves`):** Using `PlaneGenus` (`HasLargeHeight G ↔ HasModel G`) and `d = finrank ℚ K`, `statement_imp_jointStatement` and `plane_imp_mordellPlaneCurves` prove `EffectiveMordell.Statement → EffectiveMordell.JointStatement ∧ MordellPlaneCurves.Statement` with exact constant match $`(15 \delta d)^{2 \cdot 10^9 d}`$ and $`(15 \delta d)^{4 \cdot 10^{16} d}`$.
- **Sharp-to-Effective Uniform Mordell Count (`uniformMordellCountSharp_count_imp_uniformMordellCount`):** Without assuming monotonicity of intermediate iterates, `le_jump_and_invariant` and `le_iterate_jump` prove that `jump G b = G^[G^[99] b] b` preserves the invariant `∀ x, 1 ≤ G x ∧ x ≤ G x` and dominates `G` pointwise, yielding `ack_eleven_le_degreeBound` (`ack 11 (b + 5) ≤ degreeBound b` for all $`b \in \mathbb{N}`$) and `UniformMordellCountSharp.Count → UniformMordellCount.Statement`.
- **Uniform Bombieri–Lang Point-Counting Deduction & 3-to-2 Reduction (`lang_imp_count`, `uniformBombieriLang_statement_iff`):** For each piece $`Z \in \mathcal{Z}`$ in `Lang`, `vanishingIdeal_isPrime` proves that `Irred X Z` makes the vanishing ideal $`I(Z) \subset k[X_1, \dots, X_N]`$ prime, while `closed_subset` gives $`Z \subseteq X`$. Passing to $`L = \mathrm{Frac}(k[X_1, \dots, X_N] / I(Z))`$ and coordinate images $`\xi_i`$, $`Z \subseteq X`$ ensures $`\xi`$ annihilates $`I(X)`$, so `Count`'s general-type premise supplies `GeneralType k (adjoin k (Set.range ξ))`; `subsingleton_of_irred_not_dominates` then tests `∀ e, ¬ Dominates e Z` at $`e = N`$ ($`a_i = X_i`$, $`b = 1`$) to force `adjoin k (Set.range ξ) = ⊥`, making every coordinate constant on $`Z`$ (`Z.Subsingleton`). Covering `points K X ⊆ ⋃₀ 𝒵` then gives `(points K X).encard ≤ 𝒵.encard ≤ B`, proving `Lang → Count` unconditionally and reducing `UniformBombieriLang.Statement` from three conjuncts to `Uniform ∧ Lang`.
- **Lean 4 Kernel Declarations:** `statement_imp_jointStatement`, `plane_imp_mordellPlaneCurves`, `effectiveMordell_imp_joint_and_planeCurves`, `ack_eleven_le_degreeBound`, `uniformMordellCountSharp_count_imp_uniformMordellCount`, `statement_imp_uniformMordellCount`, `vanishingIdeal`, `vanishingIdeal_isPrime`, `subsingleton_of_irred_not_dominates`, `lang_imp_count`, `uniformBombieriLang_statement_iff`
- **Executable CI Verification:** [`scripts/verify_mordell_and_lang.py`](../scripts/verify_mordell_and_lang.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Common factors in proportional collisions

Let $n\ge 3$ be odd. Suppose integers satisfy $a^n-c^n=3(d^n-b^n)$, $a-c=3(d-b)$ and $d\ne b$. Then

$$
\gcd(a,c)=\gcd(b,d).
$$

The [proof](../ArithmeticJets/FueterCoprime.lean) cancels the linear factors, leaving two equal geometric sums of degree $n-1$. In a primitive solution a prime dividing both endpoints of one pair divides the other gap. At the coefficient prime three, use the power equation modulo nine. The first sum on a divisible pair contains a factor $p^{n-1}$, whereas lifting the exponent on the other pair permits only the prime part of $n$. Thus both gcds are one. Dividing out common prime factors proves equality for arbitrary scaling.

When the endpoint maxima $H$ and $D$ are consecutive, $d-b$ is relatively prime to both. Indeed, a common divisor with either maximum divides both endpoints of that pair, hence both maxima by the gcd identity. It therefore divides one. The gap is odd, so the center bound gives $|d-b|\ge 3$. This applies in particular at a prime exponent $q\ge 5$ when all four coordinates have absolute value at most $q$.

- **Lean 4 Kernel Declarations:** `first_pair_prime_gap`, `proportional_geom_eq`, `common_pow_dvd_geom`, `not_pow_dvd_geom_sum`, `proportional_coprime`, `proportional_gcd_eq`, `dvd_max_of_gap`, `consecutive_gap_unit`, `consecutive_gap_odd`, `small_height_gap_odd`
- The function `verify_proportional_centers` checks both gcds on all 81 cubic examples, including 36 primitive solutions and four with consecutive maxima. It also checks geometric-sum divisibility for odd composite exponents.

---

## Proportional collisions of odd powers

Suppose $a^n-c^n=3(d^n-b^n)$, $a-c=3(d-b)$ and $d\ne b$, with odd $n\ge 3$. For real coordinates the [center inequalities](../ArithmeticJets/FueterCenters.lean) give

$$
0<|d+b|-|a+c|<2|d-b|.
$$

For $t>0$, the function $f(x)=(x+t)^n-(x-t)^n$ is even and strictly convex. Its second derivative is positive because $n-2$ is odd. Split the longer interval into thirds. The power equation equates the average of three values of $f$ to the value at the doubled center of the shorter interval, using $t=|d-b|$ and doubling all endpoints. This average lies strictly between the central value and the value at the furthest of the three centers.

For integer coordinates the center difference is even, so $|d-b|\ge 2$. Put $H=\max(|a|,|c|)$ and $D=\max(|b|,|d|)$. The same center inequalities imply $D<H$ and $H^n<3D^n$, hence $n<H\log 3$. Indeed, orient the pairs so that $d>b$, then write the two power differences as $H^n+u^n$ and $D^n+v^n$. The residual endpoints $u=3t-H$ and $v=t-D$ satisfy both $u>v$ and $u>3v$, so $u^n>3v^n$ for either sign of $v$.

Combining this estimate with the nonproportional bound gives $q<\max(H,D)\log 3$ for every nontrivial integer collision at a prime exponent $q\ge 5$. If $\max(H,D)\le q$, the collision must be proportional and $H=D+1$. Indeed, a gap of at least two would imply $(H/D)^q\ge 1+2q/D\ge 3$ by Bernoulli's inequality.

These conditions restrict the proportional case without excluding it. For instance, $(a,b,c,d)=(5,1,-4,4)$ gives a cubic collision.

- **Lean 4 Kernel Declarations:** `centeredGap_even`, `centeredGap_deriv`, `centeredGap_strict`, `even_strict_center`, `even_center_mono`, `center_average`, `proportional_centers`, `proportional_separation`, `oriented_power_sum`, `proportional_dominance`, `gap_log_three`, `proportional_height`, `prime_collision_height`, `consecutive_maxima`
- The function `verify_proportional_centers` checks the three-term inequality for five exponents and the endpoint bounds on 81 signed cubic examples in both orientations. It also checks the consecutive maxima implication for primes from 5 through 97.

---

## A large prime dividing the common value

Suppose distinct integer pairs satisfy $F=a^q+3b^q=c^q+3d^q$ for a prime $q\ge 5$. Write $D=ad-bc$. If $\gcd(a,b)=\gcd(c,d)=1$ and $|F|>q|D|$, the [common-value theorem](../ArithmeticJets/FueterValuePrimes.lean) gives a prime $p$ with

$$
p\mid F,\qquad p\nmid D,\qquad q\mid p-1,\qquad
p\mid 3^{(p-1)/q}-1,\qquad p\ge 8q+1.
$$

The identity $(ad)^q-(bc)^q=F(d^q-b^q)$ explains the two cases. At a prime dividing both $F$ and $D$, lifting on the two cross products bounds the multiplicity in $F$ by that in $qD$. At three, divisibility of $F$ forces exactly one factor of three by coprimality. If every prime of $F$ divided $D$, then $F$ would divide $qD$. The determinant is nonzero for distinct pairs with nonzero common value.

For any prime dividing $F$ but missing $D$, the ratio of the two cross products has order $q$ and $(-a/b)^q$ is three modulo $p$. These conclusions require no coprimality assumptions. The positive even index $(p-1)/q$ cannot be two, four or six by factoring $3^2-1$, $3^4-1$ and $3^6-1$. At $q=5$ and $p=41$, the pairs $(3,1)$ and $(7,1)$ show the local bound is sharp. Their integer values differ. The result imposes no height cutoff and leaves unrestricted rational injectivity open.

- **Lean 4 Kernel Declarations:** `value_cross_eq`, `value_cross_dvd`, `escape_units`, `escape_small_indices`, `value_pair_units`, `value_three_once`, `value_determinant_lift`, `value_dvd_of_local`, `order_of_escape_prime`, `escape_three_pow`, `value_prime_bound`, `value_prime_outside`, `value_dvd_exponent_det`, `value_det_ne`, `large_value_prime`
- The function `verify_value_primes` tests the local multiplicities, the power residue condition and the boundary example.

---

## A squared congruence for the maximum of a proportional collision

Let $a^n-c^n=3(d^n-b^n)$ with integer endpoints, $k=d-b\ne 0$ and $a-c=3k$. Write $X=a+c$ and $Y=d+b$ for twice the centers. For $n\ge 1$ the [center expansion](../ArithmeticJets/FueterCenterLift.lean) gives

$$
k^2\mid 2n(X^{n-1}-Y^{n-1}).
$$

Subtracting the linear term from $(z+h)^n-(z-h)^n$ leaves a multiple of $h^3$. Applying this at $(X,3k)$ and $(Y,k)$ cancels the original powers. Division by $3k$ gives the square modulus.

Now take odd $n\ge 3$ with $n\equiv 2$ modulo three. Comparing the geometric sum on the first interval with the second power difference modulo three forces $3\mid k$. If $M=\max(|a|,|c|)=1+\max(|b|,|d|)$ and $3^e\mid k$, then

$$
3^{2e}\mid 2M-2|k|-1,\qquad 3^{2e}+2|k|+1\le 2M.
$$

Indeed $|X|-|Y|=2-2|k|$ is a unit modulo three. The two absolute centers are opposite units, so lifting the even power $n-1$ preserves the valuation of their sum. That sum is twice the positive odd integer $2M-2|k|-1$. For example, $9\mid k$ forces $M\ge 50$. At a prime exponent $q\ge 5$ in this residue class, a distinct collision of height at most $q$ automatically has proportional gaps and consecutive maxima. The bound gives a necessary condition in this range. Arbitrarily large heights remain open.

- **Lean 4 Kernel Declarations:** `center_cube_dvd`, `three_dvd_proportional_gap`, `proportional_center_square`, `opposite_mod_three`, `center_sum_lift`, `consecutive_center_lift`, `consecutive_maximum_residue`, `small_height_three_square`
- The function `verify_center_lift` checks the cubic remainder and tests full residue systems for gaps 3, 9 and 27. These modular tests use local solutions.

---

## Reduction of ten number field bounds to one

In [FieldCounts.lean](../ArithmeticJets/FieldCounts.lean), `statement_iff` reduces the ten bounds to three estimates with five exponentials. They count fields unramified outside a prescribed set of primes, count fields subject to Malle’s index constraint, and bound class group torsion. Fixing the absolute discriminant $D$ restricts ramification to primes dividing $D$. Summing over $1 \le D \le X$ gives the nearly linear bound. The comparison `five_le_six` also covers the torsion parameter $(d+1)\ell$ when $d,\ell \le g$.

The conditional theorem `malle_of_local_index` assumes that for each prime $p \mid D$ some automorphism $\sigma$ has $`0 < \mathrm{index}_K(\sigma) \le v_p(D)`$. If every positive index is at least $a$, then $\mathrm{rad}(D)^a \le D$. For $D \le X$, summing the unramified estimate over integers $1 \le m \le X^{1/a}$ therefore gives the Malle bound $`C(d,g) X^{1/a + 1/(g+1)}`$. The [combined proof](../ArithmeticJets/FieldCountReduction.lean) supplies the local hypothesis from the local index theorem above. Thus the original ten bounds are equivalent to the prescribed-ramification and class group torsion estimates with their five-exponential constants. The final step derives the torsion estimate from the first of these.

Write $D=|\mathrm{disc}(K)|$ and $d=[K:\mathbb Q]$. If $I^\ell=(x)$ and $\alpha^\ell=x$, then $I$ extends to $(\alpha)$ in $L=K(\alpha)$. At a prime of $L$, choose $c\in I$ with $c=\alpha u$ for a local unit $u$. This is possible because otherwise the extended ideal would be contained in its product with that prime. For $p\nmid \ell D$, two embeddings congruent on integers agree on $K$ by nonsingularity of the reduced trace form. Their images of $u$ have the same $\ell$-th power. In the difference of powers the geometric sum reduces to $\ell u^{\ell-1}$, which is nonzero at the prime. The two images of $u$ coincide and hence so do the images of $\alpha$. This rules out nontrivial inertia and [bounds ramification](../ArithmeticJets/KummerRamification.lean) even when $\alpha$ reduces to zero.

Let $F(d,g)$ be the original five-exponential constant. For each relative degree $i\le\ell$, the absolute degree is $di$. Forgetting the base is injective on intermediate fields inside a fixed algebraic closure. Applying the prescribed-ramification bound with $m=\ell D$ and the fixed-extension bound gives
$$
\#\mathrm{Cl}(K)[\ell]\le (\ell+1)\ell^\ell F(d\ell,g)(\ell D)^{1/(g+1)}
\le F((d+1)\ell,g)D^{1/(g+1)}.
$$
The [one-bound equivalence](../ArithmeticJets/KummerCounting.lean) leaves exactly the following open estimate. For every $d,g\ge 0$ and $m\ge 1$, the set of subfields of $\overline{\mathbb Q}$ of degree $d$ ramified only at primes dividing $m$ is finite and has cardinality at most $F(d,g)m^{1/(g+1)}$.

The function `verify_field_count_reductions` in [the verification suite](../scripts/verify_achievements.py) checks finite examples of the tower comparison and radical bound. The Kummer tests check local cancellation in residue fields and the exponent gap that absorbs the counting factors.

- **Lean 4 Kernel Declarations:** `statement_iff`, `five_le_six`, `multiplicity_of_unramified`, `nearlyLinear_of_discriminantMultiplicity`, `support_pow_le`, `malle_of_local_index`, `statement_iff_of_local_index`, `local_index_bound`, `statement_iff_two_bounds`, `exists_integral_realizing_extension`, `reducedRows_injective_of_not_dvd_discr`, `exists_local_generator`, `eq_of_pow_eq_of_sub_mem`, `prime_dvd_discr_radical`, `exists_field_cover`, `five_kummer_slack`, `torsion_of_unramified`, `statement_iff_unramified`


---

## Counting subgroups of finite 2-groups

Let $q$ count the index-two subgroups of a finite 2-group $G$. Then $G$ has a generating set of size $r$ with $2^r \le q+1$. For every $d \ge 1$ the number of subgroups of index $d$ is at most $(d!)^r$. In particular, if $q \le 2^n$ for $n \ge 1$, then $(d!)^n$ suffices. For a finite Galois extension these subgroups correspond to intermediate fields of degree $d$.

[TwoGroupCount.lean](../ArithmeticJets/TwoGroupCount.lean) starts with a minimal generating set. Omitting one element leaves a subgroup contained in a maximal subgroup of index two. Its sign character distinguishes the omitted generator from all the others. Products over distinct subsets give distinct characters, and each nontrivial character is determined by its kernel. The second bound labels the cosets so that the identity coset has label zero. The permutations of the generators determine the stabilizer of zero, recovering the subgroup even when it is not normal.

The proof uses `exists_separating_generators`, `pow_card_le_characters`, `card_characters_le`, `index_count_of_generators`, `exists_generators_card_le` and `index_count_le`. The [verification suite](../scripts/verify_achievements.py) enumerates all subgroups of three groups of order eight and of the trivial group.

---

## Sharp rigidity for square periods

Let $f:\mathbb N\to\mathbb Z$ satisfy $p\mid f(n+p^2)-f(n)$ for every prime $p$ and every $n\ge0$.
Then

$$
\limsup_{n\to\infty}\frac{\log(1+|f(n)|)}{\sqrt n}<1
\quad\implies\quad
f(n)=P(n)\text{ for all }n\ge0\text{ and some }P\in\mathbb Q[X].
$$

At equality there are continuum many nonpolynomial solutions, even with a limit.
This proves the global square-period case of §4 over the integers. Only the first congruence at each prime is used. The finite-window threshold is a separate problem.

**A recurrence with polynomial coefficients.**
In [PrimorialRecurrence.lean](../ArithmeticJets/PrimorialRecurrence.lean), put
$M(x)=\prod_{p^2\le x}p$. The prime number theorem gives $\log M(x)\sim\sqrt x$.
Choose $0\le c<1$ and $B\ge0$ with $|f(n)|\le\exp(B+c\sqrt n)$.
Set $\delta=(1-c)/5$, fix $K\delta>2$ with integral $K$, and take
$D=K^2$, $N=K(L+1)$ and $A=\lfloor\exp(\delta\sqrt N)\rfloor$ for sufficiently large $L$.

Use $D$ rows of $L+1$ coefficients from $[0,A]\cap\mathbb Z$ to form
$G_0=0$ and $G_{i+1}(n)=nG_i(n)+P_i(E)f(n)$, where $E$ is forward shift and $\deg P_i\le L$.
There are more arrays than the $M(N)^N$ possible residue vectors of the first $N$ outputs.
Subtract two colliding arrays. The resulting $P_i$ are not all zero. With $x=\max(N,n)$,

$$
|G_D(n)|\le x^{2D}(L+1)A\max_{0\le j\le L}|f(n+j)|
\le \exp((c+4\delta)\sqrt x)<M(x).
$$

Thus the first $N$ outputs vanish. Every $G_i$ inherits the congruences, so all primes $p\le\sqrt n$ divide the next output by comparison with the earlier zero at $n-p^2$. Induction gives $G_D=0$ everywhere.

**A fixed recurrence by commuting shifts.**
[ShiftContraction.lean](../ArithmeticJets/ShiftContraction.lean) takes the first nonzero row $Q$ and a common bound $R$ for the degrees and coefficient sums in absolute value of all rows and $XQ'$.
Write $T=4R+4$. The identity

$$
[Q(E)^m,n]=m(EQ'(E))Q(E)^{m-1}
$$

gives $2^m|Q(E)^mf(n)|\le H$ when $Tm\le n$, $n+Rm\le U$ and $|f|\le H$ on $[0,U]$.
Induct on $m$, working backwards from $G_D=0$ through the Horner identities at each step.
On $[Tm,2Tm]$ take $U=(2T+R)m$. Subexponential growth permits $H=2^m-1$ for large $m$.
Integrality forces vanishing. To extend every interval one place to the right, apply the next power at the new index minus $\deg Q$. All terms except the leading one already vanish. Repeating this step makes a fixed power annihilate a tail.

A shift absorbs the finite prefix. Factor the annihilator as $(X-1)^r B_0$ with $B_0(1)\ne0$.
For arbitrarily large primes avoiding $B_0(1)$, period collapse gives $p\mid\Delta^rf(n)$.
Hence $\Delta^rf=0$ over the integers, and Newton interpolation concludes the proof.

**Equality.**
[SquareEndpoint.lean](../ArithmeticJets/SquareEndpoint.lean) enumerates rational polynomials $P_n$.
At step $n$ solve the required congruences for the least residue modulo $M(n)$.
One freely chosen bit selects either the first two or the next two positive translates.
At least one avoids $P_n(n)$. This diagonal construction recovers each bit from the value at its own index, and $M(n)\le f(n)<5M(n)$ gives the asserted limit.

The main declarations are `square_limsup_rigidity`, `sharp_square_rigidity`, `horner_contraction`, `widen_windows`, `fixed_recurrence` and `square_endpoint`.
The [integer replay](../scripts/verify_sharp_rigidity.py) checks commutators, prefix divisors and the endpoint choices.

---

## End-to-end finite and global subexponential polynomial rigidity

In [FiniteRigidityBootstrap.lean](../ArithmeticJets/FiniteRigidityBootstrap.lean), the algebraic elimination and CRT kernel of [HankelRigidity.lean](../ArithmeticJets/HankelRigidity.lean) is coupled with finite box pigeonhole, Hasse-derivative `(X - 1)^r` stripping, and an elementary Chebyshev primorial lower bound to close the end-to-end finite-window and global polynomial rigidity bootstrap:

- **Integer and modular pigeonhole recurrences (`pigeonhole_int_recurrence`, `pigeonhole_mod_primorial_recurrence`):** For $`f : \mathbb{N} \to \mathbb{Z}`$ satisfying $`\lvert f(n) \rvert \le H`$ for all $`n \le M + L`$ and $`(2(L + 1) A H + 1)^M < (A + 1)^{L + 1}`$, finite box pigeonhole on $`\{0, \dots, A\}^{L + 1}`$ produces a nonzero $`Q \in \mathbb{Z}[X]`$ with $`\deg Q \le L`$ and $`\lVert Q \rVert_1 \le (L + 1) A`$ annihilating $f$ on $`\{0, \dots, M - 1\}`$ (without the height bound $`\lvert f(n) \rvert \le H`$, $`L = 0, M = A = 1, H = 0, f \equiv 1`$ satisfies $`1 < 2`$ with no nonzero constant annihilator). Binary pigeonhole into $`\prod_{p \le P_0} (\mathrm{Fin}(p^k) \to \mathbb{Z}/p\mathbb{Z})`$ produces a nonzero $`Q \in \mathbb{Z}[X]`$ of degree $`\le L`$ and $`\ell^1`$ norm $`\le L + 1`$ annihilating $f$ modulo every prime $`p \le P_0`$ across $`\{0, \dots, p^k - 1\}`$ whenever $`2 P_0^{k + 1} \le L`$.
- **Monic $(X - 1)^r$ stripping and Hasse bad-prime bound (`strip_X_sub_one_pow`, `hasseDeriv_eval_one_eq_stripped`, `stripped_eval_one_abs_le`):** Every nonzero $`Q \in \mathbb{Z}[X]`$ factors as $`Q = (X - 1)^r B`$ with $`B(1) \ne 0`$ and $`r + \deg B = \deg Q`$. Evaluating the $r$-th Hasse derivative at $`X = 1`$ gives $`(\mathcal{D}^{[r]} Q)(1) = B(1)`$ and $`0 < \lvert B(1) \rvert \le 2^{\deg Q} \lVert Q \rVert_1`$.
- **Primorial lower bound and finite/global polynomial rigidity (`two_pow_div_six_lt_primorial`, `finite_interval_polynomial_rigidity`, `finite_window_full_period_rigidity`, `global_subexponential_polynomial_rigidity`, `global_period_p_polynomial_rigidity`):** Using `Chebyshev.theta_ge`, $`2^{\lfloor P / 6 \rfloor} < \mathrm{primorial}(P)`$ holds for all $`P \ge 5184`$. For $`k \ge 1`$, $`P_0 \ge 5184`$, $`L = 2 P_0^{k + 1}`$, $`P_1 = 60 P_0^{k + 1}`$, and $`P_1^k \le N'`$ (respectively $`P_1^k \le N' + 1`$ in `finite_window_full_period_rigidity`), if $f$ has period $`p^k`$ modulo every prime $`p \le P_1`$ and satisfies $`\lvert f(n) \rvert \le H`$ for all $`n \le N' + P_1^k + L`$ (respectively $`n \le N' + L`$) with $`(L + 1) H < 2^{\lfloor P_0 / 6 \rfloor}`$, two-scale elimination cancels all prime divisors of $`B(1)`$ and produces $`r \le L`$ such that $`(\Delta^r f)(x) = 0`$ for all $`x + r \le N'`$, every contiguous $`(r + 1) \times (r + 1)`$ Hankel minor at $`x_0 + 2r \le N'`$ vanishes (`finite_interval_polynomial_rigidity`), and $f$ agrees on $`\{0, \dots, N'\}`$ with `newtonPoly f r`. Because consecutive scales satisfy $`2 (P_0 + 1)^{k + 1} \le (60 P_0^{k + 1})^k`$ (`step_degree_le_prev_horizon`) for all $`k \ge 1`$ and $`P_0 \ge 1`$, adjacent finite windows lock onto one fixed Newton polynomial (`newtonPoly_lock_of_overlap`), proving global $`\mathbb{Q}[X]`$ polynomiality whenever $f$ has period $`p^k`$ modulo every prime $p$ and subcritical growth $`\log(1 + \lvert f(n) \rvert) = o(n^{1 / (k(k + 1))})`$ ($`o(\sqrt{n})`$ at $`k = 1`$).

- **Lean 4 Kernel Declarations:** `pigeonhole_int_recurrence`, `pigeonhole_mod_primorial_recurrence`, `strip_X_sub_one_pow`, `hasseDeriv_eval_one_eq_stripped`, `stripped_eval_one_abs_le`, `two_pow_div_six_lt_primorial`, `finite_interval_polynomial_rigidity`, `finite_window_full_period_rigidity`, `step_degree_le_prev_horizon`, `global_subexponential_polynomial_rigidity`, `global_period_p_polynomial_rigidity`

## Arbitrary-dimension three-mark flag counts and rational `abc` equivalence

In [ThreeMarksAbcEquivalence.lean](../ArithmeticJets/ThreeMarksAbcEquivalence.lean), Theorem 1.3 (§1.2) of `docs/ThreeMarks.tex` is formalized across every $`r \in \mathbb{N}`$ ($`n = 2r + 1`$, $`q = 3r + 3`$) and every Boolean selection `choice : Fin r -> Bool` among the $`2^r`$ odd-dimensional three-mark hyperplane arrangements on the Veronese curve $`\iota_n([a : b]) = (a^{n - k} b^k)_{0 \le k \le n}`$ for coprime $`a, b > 0`$:

- **Veronese hyperplane realization and coordinate primitivity (`veronese_hyperplane_eval_eq`, `veronesePoint_primitive`):** Each binary form $`X^{e_X} Y^{e_Y} (X + Y)^{e_Z}`$ evaluates on coprime $`(a, b)`$ via the explicit binomial hyperplane linear form `threeMarkHyperplaneCoeff` in the primitive projective tuple `veronesePoint (2 * r + 1) a b`.
- **Sorted valuation profile and uniform flag-counting identity (`sortedValuations_eq_target`, `localFlagCost_eq`, `flagCount_eq_choose_mul_log_radical`):** For every prime $`p \mid a b (a + b)`$ with $`e = v_p(a b (a + b)) \ge 1`$, sorting the $`3r + 3`$ form valuations in decreasing order yields $`[(2r + 1) e, 2r e, \dots, e, 0, \dots, 0]`$, so the flag-truncated multiplicity $`\sum_{i = 0}^{3r + 2} \min((2r + 1 - i)_+, e_{p, i})`$ equals $`\binom{2r + 2}{2}`$ independently of $e$ and `choice` (and $0$ for $`p \nmid a b (a + b)`$), giving $`N_{\mathrm{flag}}(P, D) = \binom{2r + 2}{2} \log \mathrm{rad}(a b (a + b))`$.
- **Veronese height and equivalence to the open rational `abc` conjecture (`veroneseHeight_eq_choose_mul_log_max`, `log_max_add_sandwich`, `threeMarks_flag_ineq_at_const_iff_max_abc`, `threeMarks_flag_ineq_iff_abc`, `threeMarks_all_arrangements_uniform`):** Since $`(q - n - 1) h(\iota_n([a : b])) = (r + 1)(2r + 1) \log \max(a, b) = \binom{2r + 2}{2} \log \max(a, b)`$ and $`\log \max(a, b) \le \log(a + b) \le \log \max(a, b) + \log 2`$, dividing by $`\binom{2r + 2}{2} > 0`$ proves `ThreeMarksVojtaConjecture r choice <-> ThreeMarksAbcEquivalence.RationalAbcConjecture` (defined via `RationalAbc.NaturalInequalityAt`) for each fixed $`(r, \mathrm{choice})`$ (`threeMarks_all_arrangements_uniform`). No single dimension-independent additive constant $C$ can work uniformly across all $r$: at $`(a, b, c) = (1, 242, 243)`$ with $`\mathrm{rad}(a b c) = 66`$ and $`\varepsilon = 0.1`$, the positive difference $`\log 242 - 1.1 \log 66 > 0`$ scales by $`\binom{2r + 2}{2}`$. Both the qualitative rational `abc` conjecture and any explicit tower bound on the additive constant remain open.

- **Lean 4 Kernel Declarations:** `veronese_hyperplane_eval_eq`, `veronesePoint_primitive`, `sortedValuations_eq_target`, `localFlagCost_eq`, `flagCount_eq_choose_mul_log_radical`, `veroneseHeight_eq_choose_mul_log_max`, `log_max_add_sandwich`, `threeMarks_flag_ineq_at_const_iff_max_abc`, `threeMarks_flag_ineq_iff_abc`, `threeMarks_all_arrangements_uniform`
- **Verification.** [The standalone suite](../scripts/verify_rigidity_and_threemarks_abc.py) checks box pigeonhole recurrences (including the $`L = 0, M = A = 1, H = 0, f \equiv 1`$ omission counterexample), Hasse bad-prime bounds, primorial thresholds, 100 terms of the non-polynomial factorial-jet negative witness $`g(n) = \sum_{m = 0}^n m! \binom{n}{m}`$, all $`31`$ three-mark arrangements across $`r \in \{0, 1, 2, 3, 4\}`$ (including $`\binom{2r + 2}{2}`$ growth of the additive constant at $`(1, 242, 243)`$), and exact 1-to-1 `AuditAxioms.lean` coverage across all 47 propositions.

---

## 9. Skolem positivity

The [archived statement](https://alpo.ge/statements_only.tar.gz) in
`statements_only/SkolemPositivity.lean` has ten conjuncts. [The Lean proof](../ArithmeticJets/SkolemPositivity.lean)
establishes the following equivalence using the archive's definitions.

$$
\text{Statement}\quad⇔\quad
\text{SignThresholdEffective}\ \land\ \text{PositivityTame}.
$$

Both right-hand statements remain open in this formalization. The first asks for a computable
uniform threshold beyond which every nonempty class has the strict sign of its dominant part.
The second bundles an effective dichotomy with decision procedures for positivity and ultimate
positivity on tame inputs. The equivalence alone supplies none of those algorithms.

| Conjuncts | Reason |
|---|---|
| 1, 2 and 8 | Unconditional. Every class has an exponential-polynomial expansion with total multiplicity at most the recurrence order. For a separable recurrence all its coefficient polynomials are constant. |
| 4 and 6 | Stable and oscillating classes are tame. At dominant degree zero, the dominant part equals its leading term for all real arguments. Either some leading value is negative or the class is stable from zero. |
| 7 | At order at most five, the dominant multiplicity is at most five, hence every class is tame. |
| 9 and 10 | Apply the simple-dominant procedures from conjunct 6 to the list recurrences covered by conjunct 8. |
| 3 and 5 | These are precisely the two remaining obligations. |

### Integer decisions for global and eventual nonnegativity

The [order-two theorem](../ArithmeticJets/OrderTwoPositivity.lean) specializes the archived
`PositivityOrderFive` by changing only the length bound from five to two. For equal-length
coefficient and initial lists with nonzero constant characteristic coefficient, it gives
two primitive recursive Boolean tests. They decide whether all terms are nonnegative and
whether all sufficiently late terms are nonnegative. Orders three through five remain open
in this formalization.

Write $x_{n+2}=a x_n+b x_{n+1}$ with $a\ne0$. At negative discriminant $b^2+4a<0$,
only the zero solution qualifies. Otherwise a nonnegative tail would have to be strictly
positive, since a zero preceded by a positive term forces a negative successor.
The ratios $r_n=x_{n+1}/x_n$ would decrease by

$$
r_n-r_{n+1}=\frac{(r_n-b/2)^2-(b^2+4a)/4}{r_n}.
$$

The first ratio of the positive tail bounds all later denominators from above. This gives
a fixed positive decrement, impossible for an infinite sequence of positive ratios.

For real roots, test each parity $y_n=x_{2n+j}$ separately. Put $t=b^2+2a$,
$D=t^2-4a^2$ and let $A\ge B>0$ be the two roots of $X^2-tX+a^2$.
Writing $w=y_1-B y_0$, the normalized increments are

$$
\frac{y_{n+1}}{B^{n+1}}-\frac{y_n}{B^n}
=\frac{w}{B}\left(\frac AB\right)^n.
$$

Thus global nonnegativity on this parity is equivalent to $y_0\ge0$ and $w\ge0$.
Eventual nonnegativity holds exactly when this global test passes or $w>0$.
This also covers $A=B$. The program determines the sign of
$2w=2y_1-t y_0+y_0\sqrt D$ by comparing signs before squaring.
It uses a fixed number of integer operations, with no search over indices.

```lean
-- Example.lean
import ArithmeticJets.OrderTwoPositivity
open ArithmeticJets.OrderTwo

#eval algorithm false ([-1, 2], [-3, -2])  -- false, x n = n - 3
#eval algorithm true  ([-1, 2], [-3, -2])  -- true
```

- **Lean 4 Kernel Declarations:** `roots_test`, `nonreal_test`, `parity_roots`, `surd_correct`, `algorithm_primrec`, `test_correct`, `positivityOrderTwo`
- **Verification.** [The integer replay](../scripts/verify_order_two.py) checks 7,644 recurrences and four special cases, including sign changes after $10^{100}$ steps. The finite comparisons are regression tests. The infinite conclusions follow from the Lean proofs.


### Effective Faltings Coset Bounds, Vojta Regime Reduction, and Polar Sector Cones

In [EffectiveFaltingsAndCosets.lean](../ArithmeticJets/EffectiveFaltingsAndCosets.lean), we preserve
the specification definitions of `EffectiveFaltingsCosets` and `EffectiveFaltings` and discharge the
first two conjuncts of `EffectiveFaltingsCosets.ExplicitWith vojtaConst` unconditionally:

1. **Primitive Recursiveness and Computability of `jump`-Iterates:** Closing `Primrec` under
   exponentiation (`primrec₂_nat_pow`), bounded range sums (`primrec_sum_range_succ`), and the
   self-iterated operator `jump G b = (G^[(G^[99]) b]) b` (`primrec_jump`) establishes
   `primrec_vojtaConst` and `computable_jump_iter_vojtaConst`, proving
   $\forall j \in \mathbb{N},\; \mathrm{Computable}(\mathrm{jump}^{[j]}\ \mathrm{vojtaConst})$.
2. **Uniform Ackermann Bound via the 4-Fold Iteration Invariant:** Using $\mathrm{ack}(3, x) = 2^{x+3} - 3$
   (`DomBy`) gives $\mathrm{baseBound}\ \mathrm{constantZero}\ \mathrm{blockSize}\ k \le (\mathrm{ack}\ 4)^{[4]}(k)$.
   For every $m \ge 4$, $\mathrm{ack}(m+1, 0) \ge \mathrm{ack}(5, 0) = 65533 > 4 \times 99$ supplies the
   single-step bound $b + 396 \le \mathrm{ack}(m+1, b)$ closing the inductive step
   $(\forall x,\; G(x) \le (\mathrm{ack}\ m)^{[4]}(x)) \to (\forall b,\; \mathrm{jump}\ G\ b \le (\mathrm{ack}\ (m+1))^{[4]}(b))$
   (`jump_le_ack_succ_iter4`). (At $m = 3$, $396 > \mathrm{ack}(4, 0) = 13$ falsifies only that single-step
   shortcut $b + 396 \le \mathrm{ack}(4, b)$, whereas the 4-fold invariant itself still holds via
   $b + 397 \le (\mathrm{ack}\ 4)^{[2]}(b)$ and $b + 4 N \le 5\,\mathrm{ack}(4, b + 396) \le \mathrm{ack}(4, b + 397) \le (\mathrm{ack}\ 4)^{[3]}(b)$.)
   By contrast, naive single-level $G(x) \le \mathrm{ack}(m, x + 5) \implies \mathrm{jump}\ G\ b \le \mathrm{ack}(m + 1, b + 5)$
   genuinely fails at $b = 0$ for every $m \ge 1$: setting $G(x) := \mathrm{ack}(m, x + 5)$ gives
   $\mathrm{jump}\ G\ 0 = (G^{[G^{[99]}(0)]})(0) \ge (\mathrm{ack}\ m)^{[100]}(5) > (\mathrm{ack}\ m)^{[6]}(1) = \mathrm{ack}(m + 1, 5)$
   (e.g. $4851 > 13$ at $m = 1$). This proves `jump_iter_vojtaConst_le_ack`:
   $\forall j, b \in \mathbb{N},\; (\mathrm{jump}^{[j]}\ \mathrm{vojtaConst})(b) \le (\mathrm{ack}\ (11 + j))^{[4]}(b) \le \mathrm{ack}(12 + j,\; b + 5)$.
3. **Elimination of `AckermannBounds` and Cross-File `EffectiveFaltings` Deductions:** Proving
   nonnegativity of `coeffHeight`, `boundaryCount` (via `finsum_nonneg` and positive prime-ideal
   norms), and $1 + \log |\mathrm{discr}(F)|$ yields `OffCosetsWith.mono` and `CosetListWith.mono`.
   Specializing at $j = 5$ ($12 + 5 = 17$) and $j = 6$ ($12 + 6 = 18$) proves
   `explicitWith_imp_ackermannBounds` (`effectiveFaltingsCosets_statement_iff` eliminates
   `AckermannBounds` from `EffectiveFaltingsCosets.Statement`), `cutOutInWeight_imp_ackermannOffCosets`,
   and the cross-archive implications `effectiveFaltings_of_explicitWith`,
   `effectiveFaltings_of_statement`, and `effectiveFaltings_of_ackermann_and_laws`.

In [VojtaAndSectorBridges.lean](../ArithmeticJets/VojtaAndSectorBridges.lean), we preserve the
specification definitions of `VojtaConjecture` and `PolynomialValues` and prove two reductions:

1. **Unconditional `VojtaExplicitWith` to `VojtaBothDegrees` Reduction:** Packaging the proper closed
   locus `Data.exceptionalCloseds` at cutoffs $\max(G(g), T(g + r [k : \mathbb{Q}], \lfloor \varepsilon^{-1} \rfloor_+))$
   and $\max(G(g), T(g, \lfloor \varepsilon^{-1} \rfloor_+))$ proves `vojtaBothDegrees_of_vojtaExplicitWith`
   for arbitrary $G$ and $T$, eliminating the second top-level conjunct of `VojtaConjecture.Statement`
   (`vojtaConjecture_statement_iff`).
2. **Polar Sector Characterization for Positive Slopes:** For every $\alpha > 0$,
   `mem_sector_zero_arctan_iff` identifies $(x, y) \in \mathrm{sector}(0, \mathrm{arctan}(\alpha))$ with
   $0 \le x$, $0 \le y$, and $y \le \alpha x$ via $r = x \sqrt{1 + (y/x)^2}$ and $\theta = \mathrm{arctan}(y/x)$.
   Transporting lattice bijections between $\mathbb{N}^2$ cones and $\mathbb{Z}^2$ sectors proves
   `degreeTwo_imp_sectorPacking_totalDegree` and `sectors_iff_degreeTwo_and_not_irrational`.

- **Lean 4 Kernel Declarations:** `EffectiveFaltingsCosets.primrec_vojtaConst`, `EffectiveFaltingsCosets.computable_jump_iter_vojtaConst`, `EffectiveFaltingsCosets.jump_le_ack_succ_iter4`, `EffectiveFaltingsCosets.jump_iter_vojtaConst_le_ack`, `EffectiveFaltingsCosets.OffCosetsWith.mono`, `EffectiveFaltingsCosets.CosetListWith.mono`, `EffectiveFaltingsCosets.explicitWith_imp_ackermannBounds`, `EffectiveFaltingsCosets.cutOutInWeight_imp_ackermannOffCosets`, `EffectiveFaltingsCosets.effectiveFaltingsCosets_statement_iff`, `EffectiveFaltingsCosets.explicitWith_vojtaConst_iff`, `EffectiveFaltingsBridge.effectiveFaltings_of_explicitWith`, `EffectiveFaltingsBridge.effectiveFaltings_of_statement`, `EffectiveFaltingsBridge.effectiveFaltings_of_ackermann_and_laws`, `VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees_of_vojtaExplicitWith`, `VojtaConjecture.vojtaConjecture_statement_iff`, `PolynomialValues.mem_sector_zero_arctan_iff`, `PolynomialValues.degreeTwo_imp_sectorPacking_totalDegree`, `PolynomialValues.sectors_iff_degreeTwo_and_not_irrational`
- **Verification.** [scripts/verify_faltings_and_vojta.py](../scripts/verify_faltings_and_vojta.py) exercises the `ack 3` closure lemmas on bounded grids, evaluates `blockSize` ($k = 0\dots 15$) and `comparisonConstantDiagonal` ($k = 0\dots 3$), checks the $m = 3, b = 0$ single-step shortcut failure $396 > \mathrm{ack}(4, 0)$ alongside two-step $(\mathrm{ack}\ 4)^{[2]}$ validity and the genuine $b = 0$ counterexamples to single-level `ack m (b + 5)` jump induction ($4851 > 13$ at $m = 1$ and $(\mathrm{ack}\ 4)^{[100]}(5) > (\mathrm{ack}\ 4)^{[6]}(1) = \mathrm{ack}(5, 5)$ at $m = 4$), tests `OffCosetsWith`/`CosetListWith` monotonicity and `VojtaExplicitWith` error-term factorization, checks `sector(0, arctan alpha)` via `atan2` over $[-20, 20]^2$ and consecutive-slice prefix bijections of $f_m(a, b) = m a(a-1)/2 + a + b$ ($m \in \{1, 2, 3\}$, $0 \le a \le 45$), and verifies exact 1-to-1 `AuditAxioms.lean` coverage across all 83 propositions.


### Computing the multiplicity without finding roots

Let $u$ be an integer recurrence of order $k$ whose characteristic polynomial has nonzero
constant term. Fix **any** natural stride $L$ and offset $r$ and put $x_m=u_{Lm+r}$.
In any expansion $x_m=\sum_i Q_i(m)\beta_i^m$ with distinct nonzero complex bases and
nonzero polynomials, set $H_d=(x_{i+j})_{0\le i,j<d}$. Then

$$
\sum_i(\deg Q_i+1)
=\dim_{\mathbb C}\mathrm{span}\{E^j x:j\ge0\}
=\max\{d\le k:\det H_d\ne0\}.
$$

Here $E$ is the forward shift and $\det H_0=1$. The last test uses integer arithmetic on
the first $2k-1$ samples when $k>0$. At $k=0$ the empty expansion suffices.
One must check the **largest** nonsingular size. For $x_m=m(m-1)2^m$, both $H_1$ and
$H_2$ are singular while $\det H_3=-512$. Sampling can also lower the rank.
For $u_n=n2^n+(1-n)(-2)^n$, the order is four, but $u_{2m}=4^m$ has order one.

The [shift argument](../ArithmeticJets/SkolemDimension.lean) splits the sampled solution
space into generalized eigenspaces. On $Q(m)\beta^m$, applying $E-\beta$ takes one forward
difference of $Q$ and contributes a factor $\beta$. The exact annihilation order is therefore
$\deg Q+1$. Passing to the quotient by the shift span separates distinct frequencies even
if the starting expansion was arbitrary. Conversely the iterated differences span an invariant
space of at most the claimed dimension.

For the [determinant step](../ArithmeticJets/SkolemHankel.lean), let $D$ be the shift rank.
Restriction to the first $D$ terms is an isomorphism on the shift span. Indeed a first nonzero
term at index $m$ forces $m+1$ strict drops in the filtration by initial zeros.
A vector in the kernel of $H_D$ thus gives a combination of shifts that vanishes everywhere.
Its coefficients annihilate every window of length $D$, hence the whole coordinate space.
Larger blocks are singular by dimension.

Two finite consequences apply even when $k$ is large. If the determinants for $6\le d\le k$
vanish, the class is tame. If they vanish for $2\le d\le k$ and the class is nonempty,
it is a single nonzero geometric term. The strict sign inequality then holds for every $m\ge0$.
This last result gives threshold zero only in that case.

- **Lean 4 Kernel Declarations:** `classFormExists`, `classFormCount`, `simpleListDominant_proof`, `statement_iff`, `shiftSpan_rank`, `classFormHankel`, `tame_of_dets`, `sign_of_dets`
- **Executable verification.** [The exact replay](../scripts/verify_skolem.py) independently collects polynomial coefficients after sampling and checks 100 cases against integer determinants.
- **Source fidelity.** The 38 definitions, including `Statement`, match the archive file with SHA-256 `f161819761171e2896a388ac30e9165dc46c8e72fcbc70c5ffc856c143c32fe7`. The proofs here are independent of the archive's placeholder theorem.

### A four-sample sign threshold and an executable zero test

Let $x_m=u_{Lm+r}$ and $M=\max(1,|x_0|,|x_1|,|x_2|,|x_3|)$. Suppose the sampled
rank is at most two. The integer test above checks this by requiring $\det H_d=0$
for $3\le d\le k$. The original order $k$ can be arbitrarily large.

For the archived Skolem period $L$ and every nonempty class, Lean proves

$$
m\ge 2M+2 \quad⇒\quad
x_m\,\mathrm{dominantPart}(\beta,Q,m,m)>0.
$$

With coefficient and initial heights bounded by $H$ and $0\le r<L$, a uniform computable
threshold is $2\max(1,H)(1+kH)^{4L}+2$. This gives the sign-threshold conjunct for every
order at most two. The general effective sign threshold remains open in this project.

**Why four values suffice.** At exact rank two, $D=x_0x_2-x_1^2$ is a nonzero integer.
For the two roots $a,b$ counted with multiplicity, the projected sequence
$y_n=x_{n+1}-bx_n$ satisfies $y_{n+1}=ay_n$. Its nonzero integer span lies in
$\mathbb Z+\mathbb Z b$, so multiplication by $a$ preserves a finitely generated
nonzero module. Thus $a$ is integral, and likewise $b$. Cramer's rule makes
$s=a+b$ and $p=ab$ rational, hence integers.

* For a repeated root the sequence is $(A+Bn)a^n$. At any zero,
  $n=1-x_1/(x_1-ax_0)$, so $n\le M+1$.
* For distinct roots write $x_n=Aa^n+Bb^n$. If $|a|>|b|$, then
  $|a|-|b|\ge1$ by the integral trace and discriminant. Put $q=|a/b|$.
  Using $D=AB(a-b)^2$ and $ax_j-x_{j+1}=B(a-b)b^j$ for $j=0,2$ gives
  $\sqrt{|B/A|}\le M(|a|+1)/\max(1,|b|^2)\le M(q^2-1)$.
  The geometric-series estimate $q^{M+1}>M(q^2-1)$ gives strict dominance.
* For equal moduli put $z=a/b$. Its trace $z+z^{-1}=s^2/p-2$ is rational.
  If its reduced denominator is $d\ge2$, the monic trace recurrence gives
  denominator $d^m$ for $z^m+z^{-m}$. At a zero this trace equals
  $2-x_0^2(s^2-4p)/D$, forcing $2^m\le |D|\le2M^2$.
  An integral trace instead lies in $\{-2,-1,0,1,2\}$ and gives $z^{12}=1$.
  This last possibility would make two distinct sampled bases coincide on the
  archived period, by the splitting-field degree and the totient bound.

**Testing zeros on any progression.** The torsion case simply repeats its zero pattern
every 12 steps, starting at index zero. Consequently any zero has a witness at an index
strictly below $\max(12,2M+2)$, even when $L$ is not the archived period.
The [Lean implementation](../ArithmeticJets/RankTwoTest.lean) works directly on
$x_{n+2}=a x_n+b x_{n+1}$, including $a=0$. It carries two consecutive integers
through a bounded loop. The arithmetic cost can be large because the iteration
bound depends on the values of the samples.

```lean
-- Example.lean
import ArithmeticJets.RankTwoTest
#eval ArithmeticJets.RankTwo.hasZero (-1) 2 97 96  -- true, the sequence is 97 - n
#eval ArithmeticJets.RankTwo.hasZero (-1) 2 1 2    -- false, the sequence is 1 + n
```

- **Lean 4 Kernel Declarations:** `integral_of_geometric`, `trace_denominator`, `sampled_nontorsion`, `sign_or_period`, `sign_of_count`, `sign_of_rank_two`, `threshold_computable`, `signThreshold_order_two`, `finite_zero_test`, `hasZero_correct`
- **Executable verification.** [The integer replay](../scripts/verify_rank_two.py) checks 1,284 rank-two examples at eight consecutive indices and tests the two excluded cases.


### Shafarevich Rigid-to-Birational Bridges and Northcott Plane-Model Finiteness

In [ShafarevichAndEffectiveCurves.lean](../ArithmeticJets/ShafarevichAndEffectiveCurves.lean), we
preserve the specification definitions of `ShafarevichVarieties` and `EffectiveShafarevich` and
establish two families of unconditional structural and finiteness deductions:

1. **Conductor Positivity, Equivalence Relations, and Rigid-to-Birational Template Transfer
   (`ShafarevichVarieties`):**
   - Using nonvanishing of number-field discriminants (`NumberField.discr_ne_zero`) and positive
     prime-ideal norms on `HeightOneSpectrum (𝓞 K)` establishes `one_le_cond` ($1 \le \mathrm{cond}(S)$)
     and `cond_pos`, together with growth monotonicity `SzpiroWith.mono` and `CountWith.mono` in the
     exponent function $G$ (`szpiro_iff_exists_szpiroWith`, `count_iff_exists_countWith`).
   - `SameModel.refl`, `SameModel.symm`, and `SameModel.trans` show that valuation-ring local
     equality `SameModel` is an equivalence relation across arbitrary ambient projective dimensions;
     `Isomorphic.symm`, `Isomorphic.refl_of_isFunctionField`, `Birational.symm`, and
     `Birational.refl_of_isFunctionField` establish the corresponding symmetries on projective ideals.
   - Over the ground field $K$, `ideal_map_mvPolynomial_algebraMap_self` collapses base change along
     $\mathrm{algebraMap}\ K\ K$, proving `isomorphic_imp_birational`
     ($\mathrm{Isomorphic}\ I\ J \to \mathrm{Birational}\ K\ I\ J$). Combining this with
     `isMinimalSurface_imp_general_and_rigid` proves `birational_finset_of_rigid_isomorphic` and
     `minimalSurface_birational_of_rigid_isomorphic`: any finite template set $T$ covering
     $(\mathrm{IsRigid}\ n\ d,\; \mathrm{GoodOutside}\ n\ S)$ up to `Isomorphic` covers the same
     locus (and in particular all minimal surfaces when $n = 2$) up to `Birational K` with the
     identical finite set $T$ and zero cardinality loss.

2. **Northcott Bivariate Polynomial Finiteness and Effective-to-Qualitative Curve Shafarevich
   (`EffectiveShafarevich`):**
   - Proves `one_le_conductorSize` ($1 \le \mathrm{conductorSize}\ F\ S$), `conductorSize_pos`,
     `HasPlaneModel.mono`, `SmallModel.mono`, and both `primrec_ack28_shift` (via
     `primrec_ack_section`) and `computable_ack28_shift` for $b \mapsto \mathrm{ack}(28, b + 5)$.
   - Using nonnegativity of `AbcStatement.absoluteLogHeight` (`absoluteLogHeight_nonneg`,
     `absoluteLogHeight_zero`) bounds every individual coefficient's logarithmic height by
     $[F : \mathbb{Q}] \cdot \max(B, 0)$ (`coeff_logHeight₁_le_of_sum_le`), while total degree
     $\le N$ forces vanishing outside $\{0, \dots, N\}^2$ (`coeff_eq_zero_of_totalDegree_le`).
     Injecting into functions on $\mathrm{Fin}(N + 1) \times \mathrm{Fin}(N + 1)$ valued in the
     Northcott-finite set $\{x \in F : \mathrm{logHeight}_1(x) \le [F : \mathbb{Q}] \max(B, 0)\}$
     (`NumberField.finite_setOfPred_logHeight₁_le`) proves
     `finite_bivariate_of_totalDegree_and_height_le` unconditionally over every number field $F$.
   - Deduces `qualitative_shafarevich_of_smallModel`,
     `qualitative_shafarevich_fixed_genus_of_smallModel`, and
     `qualitative_shafarevich_of_statement`: assuming `SmallModel A` (or
     `EffectiveShafarevich.Statement`), for every number field $F$, finite set of primes $S$, and
     genus bound $g$, there exists a finite set $\mathcal{T}$ of irreducible bivariate polynomials over
     $F$ of total degree $\le 8g - 8$ such that every smooth proper geometrically integral curve $C$
     over $F$ with $2 \le C.\mathrm{genus} \le g$ and good reduction outside $S$ admits generating
     coordinates `z : Fin 2 → C.field` with `IntermediateField.adjoin F (Set.range z) = ⊤` and
     `MvPolynomial.aeval z G = 0` for some $G \in \mathcal{T}$.

- **Lean 4 Kernel Declarations:** `ShafarevichVarieties.one_le_cond`, `ShafarevichVarieties.SzpiroWith.mono`, `ShafarevichVarieties.CountWith.mono`, `ShafarevichVarieties.SameModel.refl`, `ShafarevichVarieties.SameModel.symm`, `ShafarevichVarieties.SameModel.trans`, `ShafarevichVarieties.Isomorphic.symm`, `ShafarevichVarieties.Birational.symm`, `ShafarevichVarieties.isomorphic_imp_birational`, `ShafarevichVarieties.isMinimalSurface_imp_general_and_rigid`, `ShafarevichVarieties.birational_finset_of_rigid_isomorphic`, `ShafarevichVarieties.minimalSurface_birational_of_rigid_isomorphic`, `EffectiveShafarevich.one_le_conductorSize`, `EffectiveShafarevich.HasPlaneModel.mono`, `EffectiveShafarevich.SmallModel.mono`, `EffectiveShafarevich.primrec_ack28_shift`, `EffectiveShafarevich.computable_ack28_shift`, `EffectiveShafarevich.finite_bivariate_of_totalDegree_and_height_le`, `EffectiveShafarevich.qualitative_shafarevich_of_smallModel`, `EffectiveShafarevich.qualitative_shafarevich_fixed_genus_of_smallModel`, `EffectiveShafarevich.qualitative_shafarevich_of_statement`
- **Executable verification.** [scripts/verify_shafarevich_and_effective_curves.py](../scripts/verify_shafarevich_and_effective_curves.py) checks conductor lower bounds across sample number fields, verifies bounded-degree ($m \in \{0, 1, 2\}$) $`\mathrm{GL}_3`$-matched `Local`-ratio equality across Laurent DVRs for the projectively isomorphic conics $x(t) = (1, t, t^2)$ and $x'(t) = (1, t + 1, t^2)$ alongside the one-way cuspidal cubic counterexample $x'' = (1, t^2, t^3)$ ($g(1, 0, 0) \neq 0$, `Birational Q` without `SameModel`), verifies exact Northcott bivariate polynomial counts at $B = 0$ over $\mathbb{Q}$ ($3^{(N+1)(N+2)/2}$ for $N = 0, 1, 2$) and $\mathbb{Q}(i)$ ($5^3 = 125$ at $N = 1$) together with $(N + 1) \times (N + 1)$ grid injectivity at both $(N = 1, B = \log 2)$ and $(N = 2, B = \log 2)$ and explicit $\mathbb{Q}[X_0, X_1]$ irreducibility filtering $`\mathcal{T} \subseteq S_{2, \log 2}`$, and checks 1-to-1 `AuditAxioms.lean` coverage across all 38 propositions.


---

## A square-root height bound for integral characteristic roots

Suppose an integer recurrence of order $k$ satisfies the simple recurrence hypotheses in
[the Skolem statement](../ArithmeticJets/SkolemProblem.lean). The initial values and
coefficients have absolute value at most $H$, and the constant coefficient is nonzero.
Assume its characteristic polynomial has $k$ distinct integer roots. Put $B=1+kH$ and

$$
M=\lfloor\sqrt H\rfloor\, k\bigl(1+18(1+\lfloor\log_2 B\rfloor)\bigr).
$$

From index $2M$ onwards the sign, including zero, depends only on parity. Consequently
global nonnegativity and the existence of a zero are decided by the prefix through
$2M+1$ inclusive. Ultimate nonnegativity needs only the two values at $2M$ and $2M+1$.
For $k,H>0$ the two sign conclusions and the zero-periodicity conclusion hold at the
exact larger cutoffs and period in the archived statement.

Vandermonde inversion gives the exponential expansion. On each parity, collect equal
squares and discard cancellations, including an entire vanishing parity. For $d$ active
squares, applying the $d-1$ shifts $E-q$ for all competing squares $q$ projects onto
one amplitude times a nonzero product of integer gaps. This integer projection and
the first $d$ samples bound the ratio of any two active amplitudes by $B^{2k+4d}$.

The key saving comes from factoring two distinct monic linear factors over the integers.
For magnitudes $0<s<t$ their product divides the absolute constant coefficient, so
$s^2\le st\le H$. Thus the squared bases have ratio at least
$1+1/\lfloor\sqrt H\rfloor$. Every block of $\lfloor\sqrt H\rfloor$ parity steps
at least doubles the relative contribution of the largest active base. The stated
number of blocks beats even $kB^{18k}$, giving strict dominance. Zero height and
order zero are handled separately.

- **Lean 4 Kernel Declarations:** `integer_stable`, `finite_tests`, `integer_explicit`, `pair_root_bound`, `integer_projection`, `collect_separated`, `explicit_tests`
- [Lean proof](../ArithmeticJets/IntegerRootCutoff.lean) and [exact CI replay](../scripts/verify_real_sign.py) on 264 recurrences of orders one through six and eight.

## Effective signs and zeros for all simple real spectra

Let $u$ be an integer recurrence of order $k$ whose coefficients and first $k$ terms
have absolute value at most $H$. Assume the characteristic polynomial $\chi$ is
separable, has nonzero constant coefficient, and splits over the reals. Only the
splitting hypothesis is added to the [archived simple inputs](../ArithmeticJets/SkolemProblem.lean).
Write $B=1+kH$ and for positive order set

$$
L=B^{2(k-1)},\qquad M=L k\bigl(1+18(1+\lfloor\log_2 B\rfloor)\bigr).
$$

**Theorem.** For each $r=0,1$, either $u_{2m+r}$ vanishes for all $m$, or it is
strictly positive for every $m\ge M$, or it is strictly negative for every $m\ge M$.
The inclusive prefix through $2M+1$ therefore decides global nonnegativity and the
existence of a zero. Ultimate nonnegativity needs only the two terms at $2M$ and
$2M+1$. Order zero gives the zero sequence. Lean also proves $M\le20kB^{2k-1}$
for positive order and the three conclusions at the original archived sign and
zero cutoffs, including the prescribed zero period.

**Proof.** Write $u_n=\sum_i c_i x_i^n$ using the real roots $x_i$ and Vandermonde
inversion. Put $R_i=\max(1,|x_i|)$. Evaluating at the imaginary unit gives
$\prod_i R_i\le|\chi(\mathrm{i})|\le B$. The key observation is that the absolute
product of the nonzero eigenvalues of an integer matrix equals the absolute value
of its lowest nonzero characteristic coefficient, hence is at least one.
The [matrix argument](../ArithmeticJets/SpectrumProduct.lean) applies this twice.

1. For the companion matrix $C$, the Kronecker difference of $C^2$ with itself
   has eigenvalues $x_i^2-x_j^2$. Normalize each off-diagonal factor by $R_i^2 R_j^2$,
   replacing zero gaps by one before normalizing. All normalized factors are at most
   one. The total denominator is at most $L^2$. Keeping both orders of one unequal
   pair gives $x_j^2\ge(1+1/L)x_i^2$ whenever $x_j^2>x_i^2$.
2. Apply the moment functional $T^j\mapsto u_j$ to the divided difference
   $(\chi(T)-\chi(X))/(T-X)$. The resulting integer polynomial $N$ satisfies
   $N(x_i)=c_iD(x_i)$ for $D=\chi'$. Both polynomials are bounded at $x$ by
   $B^2\max(1,|x|)^{k-1}$. On parity $r$ put $P(X)=X^rN(X)$. If $x,-x$ both
   occur, combine their contributions before taking the lower bound. The common
   numerator is $P(X)D(-X)+P(-X)D(X)$, bounded by $B^5\max(1,|X|)^{2k}$.
   For each polynomial $G$ used here, apply the product observation to $G(C)$.
   A nonzero value $G(x_i)$ cannot be smaller in modulus than the reciprocal of
   the product bound for the other values. This argument allows exact cancellations.

After equal squares are collected, [the amplitude estimates](../ArithmeticJets/SpectrumAmplitude.lean)
give $B^{-11k}\le |A|\le B^{6k}$ for each nonzero amplitude. Every block of $L$
parity steps at least doubles the leading term relative to each smaller term.
The chosen $M$ makes the leading term strictly dominate the entire remainder.
This proves the [real-root case of #69](https://github.com/agalatan/arithmetic-jets/issues/69).
General nonreal spectra remain open.

**Execution.** [The list procedure](../ArithmeticJets/SpectrumList.lean) accepts
coefficients ordered oldest first and an equal-length initial list. It uses the sum
of the absolute input entries as $H$ and scans the prefix once. Its three booleans
report global nonnegativity, ultimate nonnegativity and existence of a zero, in that
order. It assumes the stated polynomial hypotheses. No roots are supplied or
computed during the scan. The cutoff can make direct execution impractical.

- **Lean 4 Kernel Declarations:** `nonzero_spectrum_product`, `spectrum_gap`, `spectrum_numerator`, `amplitude_bounds`, `real_parity_sign`, `real_stable`, `realCutoff_le`, `real_explicit`, `realTests`, `realTests_correct`
- [Main theorem](../ArithmeticJets/RealSpectrum.lean) and [exact CI replay](../scripts/verify_real_spectrum.py) over $\mathbb Q(\sqrt5)$ on 20 recurrences with 685 samples, including opposite irrational roots and cancellations.

## Effective Skolem algorithms

For integer linear recurrences, the seven assertions of `SkolemProblem.lean` are equivalent
to two explicit estimates. The first requires periodicity of the zero set strictly after
the stated cutoff. The second requires both the eventual and finite sign tests for simple
recurrences. These estimates remain open.

The proof evaluates integer states by primitive recursion, padding a short initial list
with zeros. The two list encodings use opposite coefficient orders. Reversing the
coefficients identifies their sequences on equal-length inputs. For a cutoff $B$ and
period $L$, record all zeros through $B$ and start one progression at each zero among
$B+1,\ldots,B+L$. The first-zero bound itself costs no extra period. Linear dependence
among $N+1$ states spaced $L$ steps apart extends a zero progression backwards whenever
its preceding index is at least $NL$. This also works for singular transitions.

- **Lean 4 Kernel Declarations:** `skolemStatement_iff`, `zeroTable_spec`, `primrec_recSeqList`, `listRecurrence_eq_recSeqList`, `positivityDecision_of_finite`, `orbit_zero_backstep`
- The CI replay checks coefficient order, padding and the strict cutoff in [the achievement suite](../scripts/verify_achievements.py). The [Lean reduction](../ArithmeticJets/SkolemProblem.lean) proves the equivalence for all inputs.

---


## Computability of explicit bounds

[ExplicitBounds.lean](../ArithmeticJets/ExplicitBounds.lean) proves that the explicit Skolem search bound and the sharp Szpiro field constant are primitive recursive, even when the height of the exponential tower depends on the input. This concerns only the evaluation of the constants. [SkolemPeriod.lean](../ArithmeticJets/SkolemPeriod.lean) shows that a zero set periodic after a cutoff gives the explicit first-zero bound with no extra period: along a progression with period $L$, a tail of zeros of a recurrence of order $N$ extends back one step whenever the preceding index is at least $NL$, even for singular transitions. The periodicity itself remains open.

- **Lean 4 Kernel Declarations:** `primrec_tower`, `computable_skolemExplicit`, `computable_szpiroFieldSharpConst`, `orbit_zero_backstep`, `skolemBound_of_periodic`, `skolemBound_explicit_of_periodic`

---

## Divisoriality of logarithmic pluricanonical forms (`BombieriLangHeights.LogFormsAreDivisorial`)

In [LogFormsDivisorial.lean](../ArithmeticJets/LogFormsDivisorial.lean), the classical logarithmic-to-divisorial comparison `BombieriLangHeights.LogFormsAreDivisorial` from the `BombieriLangHeights` specification is proved unconditionally across all projective log pairs $(X, D)$ of dimension $n$ over $\mathbb{Q}$:

- **Dimension $n = 0$ Vacuity & Abhyankar–Zariski DVR Theorem for Divisorial Valuations:** For $n = 0$, every pair's function field $K$ is algebraic over $\mathbb{Q}$, forcing every `ValuationSubring K` containing $\mathbb{Q}$ (the first clause of `IsDivisorial ℚ P.n O`) to equal `⊤` ($O = K$) with non-unit maximal ideal `maximalIdeal O = {0}`, contradicting `O ≠ ⊤` (`valuationSubring_eq_top_of_isAlgebraic`, `not_isDivisorial_of_n_eq_zero`). For $n = d + 1 \ge 1$, the residual transcendence witness `z : Fin d → P.K` generates the residue rational function field $`L = \mathbb{Q}(z_1, \dots, z_d) \subseteq O`$ (`residualField`, where `O.valuation` is $1$ on $`L^\times`$), and adjoining any nonzero $`s_0 \in \mathfrak{m}_O`$ produces a transcendence basis `Fin.cons s₀ z` of $K / \mathbb{Q}$ (`algebraicIndependent_cons_of_val_lt_one`) so that $K$ is a finite separable extension of $`L(s_0) = \mathrm{Frac}(L[T])`$ (`transcendenceBasis_and_finiteDimensional_over_adjoin`). Because the single-variable polynomial ring $L[T]$ (`Polynomial (residualField O z hz_val)`) is a one-dimensional principal ideal domain, its integral closure $B$ in $K$ is a Dedekind domain inside $O$ whose localization $`B_{\mathfrak{m}_O \cap B}`$ maps bijectively onto $O$ (`dvr_bijective_of_dedekind_subring`), proving `IsDiscreteValuationRing O` (`isDiscreteValuationRing_of_isDivisorial`) and `Algebra.EssFiniteType (Polynomial L) O` (`dvr_and_essFiniteType_of_val_lt_one`).
- **Logarithmic Kähler Extension & Adapted-Basis Pole Cancellation:** At any divisorial valuation $O$ centered on projective chart $b$ (`P.chart b ⊆ O`), choosing an irreducible uniformizer $`\pi \in \mathfrak{m}_O`$ and localizing $L[T]$ at $`q_0 = \mathfrak{m}_O \cap L[T]`$ yields an unramified local extension $`R_0 \to O`$ (`Algebra.FormallyUnramified R₀ O`), so every dual basis derivation $`D_l`$ of $`u_{\mathrm{on}} = (\pi, z)`$ preserves $O$ (`derivation_mem_of_uniformizer_and_residual`) and $`\mathrm{logJacobian}(v) = \det(D_l(v_i) / v_i) \cdot c_{\det}`$ (`logJacobian_eq_det_mul_changeOfBasis`). Off the boundary ($`\exists j,\, v_O(G_j) = 1`$), choosing $`u_{\mathrm{off}} = (1 + \pi, z)`$ gives $`v_O(u_{\mathrm{off}, i}) = 1`$ while `UnitOff` forces $`w_{a,e,i} \in O^\times`$, so $`\mathrm{logJacobian}(w_{a,e}) / \mathrm{logJacobian}(u_{\mathrm{off}}) \in O`$. On the boundary ($`v_O(G_j) < 1`$ for all $j$), factoring each `UnitOff` element as $`w_{a,e,i} = v_i \pi^{k_i}`$ ($`v_i \in O^\times`$, $`k_i \in \mathbb{Z}`$) via $`D_l(v_i \pi^{k_i}) / (v_i \pi^{k_i}) = D_l(v_i)/v_i + k_i D_l(\pi)/\pi`$ (`derivation_mul_zpow_div`) isolates at most a simple $`\pi^{-1}`$ pole in column $`l_0`$ ($`\det(D_l(w_{a,e,i})/w_{a,e,i}) \in \pi^{-1} O`$), which cancels the simple $`\pi^{-1}`$ pole of $`\det(D_l(u_{\mathrm{on}, i})/u_{\mathrm{on}, i}) = (\pi \prod_r z_r)^{-1}`$ to yield $`\mathrm{logJacobian}(w_{a,e}) / \mathrm{logJacobian}(u_{\mathrm{on}}) \in O`$. Summing $`f / x_b^k = \sum_a c_a \prod_{e=1}^m \mathrm{logJacobian}(w_{a,e})`$ with `RegularAt` coefficients $`c_a \in O`$ and retaining the homogeneous chart twist $`x_b^k`$ places $`f / (x_b^k \cdot \mathrm{logJacobian}(u)^m) \in O`$, proving `IsDivisorialForm P m k f` and `BombieriLangHeights.LogFormsAreDivisorial` (`logFormsAreDivisorial`).
- **Lean 4 Kernel Declarations:** `IsDivisorial`, `RegularAt`, `UnitOff`, `logJacobian`, `IsLogForm`, `IsDivisorialForm`, `LogFormsAreDivisorial`, `not_isDivisorial_of_n_eq_zero`, `algebraicIndependent_cons_of_val_lt_one`, `dvr_bijective_of_dedekind_subring`, `dvr_and_essFiniteType_of_val_lt_one`, `isDiscreteValuationRing_of_isDivisorial`, `derivation_mem_of_uniformizer_and_residual`, `derivation_mul_zpow_div`, `logJacobian_eq_det_mul_changeOfBasis`, `logFormsAreDivisorial`
- **Executable CI Verification:** [`scripts/verify_log_forms_and_bridges.py`](../scripts/verify_log_forms_and_bridges.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Cross-archive `abc` hierarchy & quantitative Ridout-to-Roth Diophantine bridges

In [AbcAndRidoutBridges.lean](../ArithmeticJets/AbcAndRidoutBridges.lean), the implication hierarchy connecting `AbcInequalityRelative`, `AbcInequalityFields`, `AbcInequalityRationals`, and `RationalAbc.Fits`, together with the quantitative and recursion-theoretic reduction from `EffectiveRidout` to `EffectiveRoth`, are formalized unconditionally:

- **Number-Field & Rational `abc` Equivalence Bridges:** `AbcInequalityFields.Statement` is a three-conjunct specification (`SharpInequalityAllDegrees ∧ SharpInequalityFixedDegree ∧ InequalityFixedDegree`); `abcFields_statement_iff` proves it is equivalent to its last two conjuncts together (`SharpInequalityFixedDegree ∧ InequalityFixedDegree`) via `sharpAll_of_sharpFixed` ($d = 0$ vacuous by `0 < finrank ℚ F`, $d \ge 1$ double- vs triple-exponential tower dominance), and `abcFields_of_abcRelative` derives all three conjuncts unconditionally from `AbcInequalityRelative.Statement` (`sharpFixed_of_relative` and `inequalityFixed_of_slopeOne`). In degree $d = 1$ (`finrank ℚ F = 1`), `ratEquivOfFinrankOne`, `absoluteLogHeight_ratEquiv`, `heightOneOfFinrankOne_absNorm_and_val`, and `logarithmicRadical_ratEquiv` identify `absoluteLogHeight` and `logarithmicRadical` at $`q \in \mathbb{Q} \setminus \{0, 1\}`$ with $`\log \max(\lvert q.\mathrm{num}\rvert, q.\mathrm{den})`$ and $`\log \mathrm{rad}(\lvert q.\mathrm{num}\rvert \cdot \lvert q.\mathrm{num} - q.\mathrm{den}\rvert \cdot q.\mathrm{den})`$, proving the zero-loss equivalence `sharpInequalityAt_one_iff` (`SharpInequalityAt 1 ε C ↔ NaturalInequalityAt ε (Real.exp C)`), `sharpAt_one_of_abcRationals`, and the global three-site Wronskian jet equivalence `sharpInequalityAt_one_iff_fits` (`RationalAbc.Fits`).
- **Quantitative & Computable `EffectiveRidout` $\to$ `EffectiveRoth` Transfer:** Specializing `RidoutWith C` to the empty prime set (`S = ∅`) on the reduced pair $`(x', y') = (x / \gcd(x, y), y / \gcd(x, y))`$, coupled with the Cauchy root bound $`\lvert\alpha\rvert \le 1 + \lVert f\rVert_1`$ (`abs_root_le_one_add_coefficientNorm`) and the calculus-free `liouville_algebraic_bound` ($`1 \le \lvert\alpha - x'/y'\rvert`$ or $`1 \le d(2 + \lVert f\rVert_1)^d (y')^d \lvert\alpha - x'/y'\rvert`$), proves `rothWith_of_ridoutWith_bound`: `RidoutWith C` implies `RothWith C'` whenever $`1 \le C'(d, n)`$ and $`d(C(d, n) + 2) \le 2 C'(d, n)`$ for $d \ge 2$. This supplies the unconditional threshold `rothFromRidoutThreshold C d n = (d + 1) * (C d n + 3)` across all $C$ and all integer pairs $(x, y)$ including $x = 0$ (`rothWith_of_ridoutWith`), the offset-free threshold `max 2 ((d + 1) * C d n)` when $`2 \le C(d, n)`$ (`rothWith_max_two_mul_of_ridoutWith`), and `computable_roth_of_effectiveRidout` (`EffectiveRidout.Statement → ∃ C, Computable₂ C ∧ RothWith C` via `primrec_ridoutExplicit`).
- **Lean 4 Kernel Declarations:** `abcFields_statement_iff`, `abcFields_of_abcRelative`, `absoluteLogHeight_ratEquiv`, `heightOneOfFinrankOne_absNorm_and_val`, `logarithmicRadical_ratEquiv`, `sharpInequalityAt_one_iff`, `sharpAt_one_of_abcRationals`, `sharpInequalityAt_one_iff_fits`, `effectiveRoth_statement_iff`, `abs_root_le_one_add_coefficientNorm`, `liouville_algebraic_bound`, `rothWith_of_ridoutWith_bound`, `rothWith_of_ridoutWith`, `rothWith_max_two_mul_of_ridoutWith`, `primrec_ridoutExplicit`, `computable_roth_of_effectiveRidout`
- **Executable CI Verification:** [`scripts/verify_log_forms_and_bridges.py`](../scripts/verify_log_forms_and_bridges.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Arbitrary-dimension three-mark hyperplane general position (§8)

In [ThreeMarksGeneralPosition.lean](../ArithmeticJets/ThreeMarksGeneralPosition.lean), the arbitrary-dimension general-position criterion for degree $n$ three-mark edge forms $`X^{\mathrm{expX}} Y^{\mathrm{expY}} (X + Y)^{\mathrm{expZ}}`$ ($\mathrm{expX} + \mathrm{expY} + \mathrm{expZ} = n$ with at least one exponent $0$, `EdgeForm`) and the general-position theorem for all $2^r$ odd-dimensional three-mark radical arrangements ($n = 2r + 1$, $q = 3r + 3$) are proved unconditionally by induction on $n$ via rectangular Cauchy–Binet expansion:

- **Rectangular Cauchy–Binet $(1 + X)$-Factorization & Multiplicity-Guarded Positivity:** For any commutative ring $R$, any $m \times n$ matrix $A$, and any $n \times m$ matrix $B$, `det_mul_rect` expands $\det(AB)$ into the sum of products of maximal $m \times m$ minors across all $m$-element subsets (`det_single_one_col`, `det_mul_noninjective_zero`). For the lower-bidiagonal $(1 + X)$-multiplication matrix ($`T_{r,k} = 1`$ if $`u_k = y_r`$ or $`u_k + 1 = y_r`$, else $0$, along strictly increasing row and column selections $y, u$), `bidiag_minor_det` proves $\det T[y, u] = 1$ when $`u_k \le y_k \le u_k + 1`$ for all $k$ and $\det T[y, u] = 0$ otherwise. Factoring the reduced Type-B/Type-C submatrix $`M_n(y; s, h)`$ through one $(1 + X)$ step into the divided degree $(n - 1)$ matrix $`\widetilde{M}_{n-1}`$ (`edgeSubmatrix_eq_mul_divided`) and peeling boundary zero-exponent columns (`dividedSub_peel_left`, `dividedSub_peel_right`) proves universal total nonnegativity $\det M_n \ge 0$ (`edgeSubmatrix_det_nonneg`) and strict positivity $\det M_n \ge 1$ under the reduced threshold bounds (`edgeSubmatrix_det_pos`). Consequently, `edgeFormMatrix_det_ne_zero` proves $\det(\mathrm{edgeFormMatrix}\;F) \ne 0$ for every $(n + 1)$-tuple $F$ of pairwise distinct degree $n$ edge forms (`Function.Injective F`) satisfying all **three exponent-threshold multiplicity bounds** $`\#\{l \in \mathrm{Fin}(n + 1) : t \le W(F_l)\} \le n + 1 - t`$ for every $1 \le t \le n$ and each mark $W \in \{\mathrm{expX}, \mathrm{expY}, \mathrm{expZ}\}$ (distinctness alone does not suffice: at $n = 3$, $`X^3, Y^3, X^2 Y, X^2(X + Y)`$ violate the $X$-threshold at $t = 2$ and satisfy $`X^2(X + Y) = X^3 + X^2 Y`$).
- **Unconditional $2^r$ Odd-Dimensional Three-Mark Radical Arrangements:** For every $r \in \mathbb{N}$ and every Boolean choice $\mathrm{choice} : \mathrm{Fin}\;r \to \mathrm{Bool}$, `oddRadicalForm r choice` defines the $q = 3r + 3$ degree $(2r + 1)$ edge forms of the selected three-mark radical arrangement in $\mathbb{P}^{2r + 1}$. `oddRadicalForm_injective` proves pairwise distinctness and `oddRadicalForm_mark_count` proves the three exponent-threshold multiplicity bounds $`\#\{m \in \mathrm{Fin}(3r + 3) : t \le W(\mathrm{oddRadicalForm}\;r\;\mathrm{choice}\;m)\} \le (2r + 1) + 1 - t`$ for all $1 \le t \le 2r + 1$ and $W \in \{\mathrm{expX}, \mathrm{expY}, \mathrm{expZ}\}$, proving that every $(2r + 2)$-form selection has nonzero determinant over $\mathbb{Z}$ and $\mathbb{Q}$ (`odd_radical_arrangement_det_ne_zero`, `odd_radical_arrangement_rat_det_ne_zero`).
- **Lean 4 Kernel Declarations:** `EdgeForm`, `edgeCoeff`, `edgeFormMatrix`, `oddRadicalForm`, `det_mul_rect`, `bidiag_minor_det`, `edgeSubmatrix_eq_mul_divided`, `edgeSubmatrix_det_pos`, `edgeFormMatrix_det_ne_zero`, `oddRadicalForm_injective`, `oddRadicalForm_mark_count`, `odd_radical_arrangement_det_ne_zero`, `odd_radical_arrangement_rat_det_ne_zero`
- **Executable CI Verification:** [`scripts/verify_height_transfer_and_flags.py`](../scripts/verify_height_transfer_and_flags.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py) (exhaustively checks all $5{,}946$ $(n + 1)$-subsets for $1 \le n \le 5$, all maximal minors of all $2^r$ odd arrangements for $n \in \{3, 5\}$, and sampled maximal minors and divided-matrix witness slices $`\det M_n \ge \det \widetilde{M}_{n-1}[S_1] \ge 1`$ across every integer $n \in \{6, \dots, 20\}$)

---

## Function-field `Site` height-transfer & unconditional Fueter–Pólya Diophantine bridges (§§7–8)

In [HeightTransfer.lean](../ArithmeticJets/HeightTransfer.lean), the specification interfaces of `BombieriLangHeights` (`Bounded`, `Exceptional`, `Site`, `Site.Size`, `Site.volume`), `FueterPolyaConjecture` (`PairingUnique`, `RatInjective`), `PolynomialValues` (`sector`, `DegreeTwo`), `FourTermEquation` (`primeLogCount`, `HeightLe`, `OffLines`), and `FueterPolyaExplicit` (`InjectiveFrom`) are formalized inside `ArithmeticJets.HeightTransfer` and connected by three unconditional bridges:

- **Explicit Function-Field `abcSite` & Bounded Specialization Equivalence:** Over $`K = \mathbb{Q}(t)`$ (`RatFunc ℚ`), `abcSite : Site 2` equips the projective triple $`x = [1, t, 1 - t]`$ with transcendence basis $T = [t]$ (`isTranscendenceBasis_ratFunc_X`) and unique dual derivation $\frac{d}{dt}$ (`derivation_ratFunc_eq_smul`, `ratFuncDerivBasis_zero`). Its algebraic size threshold satisfies `abcSite.Size g ↔ 2 ≤ g` (`abcSite_size_iff`), every coprime integer triple $a + b = c$ ($c \ne 0$, $\gcd(a, c) = 1$) satisfies `Specialises abcSite.x ![1, (a : ℚ) / c, (b : ℚ) / c]` (`abcSite_specialises`), and $\ell^1$-norm submultiplicativity on $`t^i(1 - t)^j`$ (`polyL1_X_pow_one_sub_X_pow`) proves the exact Liouville zero-transfer theorem `abcSite_bounded_eval_zero_iff`: for every `Bounded g P` and coprime $a + b = c$ with $4^g < \lvert c\rvert$, $`P(1, a/c, b/c) = 0 \iff P(1, t, 1 - t) = 0`$.
- **Unconditional Quadratic Fueter–Pólya Theorem & Polar Sector Bridge:** For every $`f \in \mathbb{R}[X_0, X_1]`$ of total degree $\le 2$ inducing a bijection $e : \mathbb{N} \times \mathbb{N} \simeq \mathbb{N}$, `fueter_polya_quadratic` proves unconditionally that $`2 f = (X_0 + X_1)^2 + 3 X_0 + X_1`$ or $`2 f = (X_0 + X_1)^2 + X_0 + 3 X_1`$: it extracts an integer quadratic representation `quadFormInt` (`mvPoly_fin2_deg2_eq_quadForm`), proves $a > 0$ and $c > 0$ (`quadFormInt_pos_lead`), proves discriminant vanishing $`a c - B_0^2 = 0`$ (`quadFormInt_cayley_disc_zero`) via an explicit algebraic Cayley/Brahmagupta collision on $\mathbb{N}^2$ (`quadFormInt_cayley_collision`), pinches the leading coefficients to $(1, 1, 1)$ by disjoint rectangle packing in a triangle (`quad_packing_contradiction`, `quadFormInt_lead_eq_one`), and pins the linear and constant terms via explicit axis/diagonal collisions and values at $e^{-1}(0), e^{-1}(1), e^{-1}(2)$. Combined with the first-quadrant polar equivalence `sector_zero_pi_div_two_iff` ($`(u, v) \in \mathrm{sector}\;0\;(\pi/2) \iff 0 \le u \land 0 \le v`$, handling $(0, 0)$ directly at $(r, \theta) = (0, 0)$ and nonzero points via `Real.arccos` at $`u / \sqrt{u^2 + v^2}`$), `degreeTwo_imp_pairingUnique` proves `DegreeTwo → PairingUnique`.
- **Unconditional Diophantine Reduction `OffLines → InjectiveFrom (ack 13 30)`:** For odd $n \ge 3$ and any distinct rational pair $p \ne q$ in $\mathbb{Q}^2$ with $`p_1^n + 3 p_2^n = q_1^n + 3 q_2^n`$, `fueter_fourTerm_offLines` proves all six two-term subsums of $c = [1, 3, -1, -3]$ and $`x = [p_1, p_2, q_1, q_2]`$ are nonzero (combining odd-power injectivity on $\mathbb{Q}$ with $3$-adic descent `rat_pow_pm_three_eq_zero`), while `fueter_collision_logHeight_ge_log_two` clears denominators and uses balanced-ternary distinctness on $\{-1, 0, 1\}^2$ to prove $`\mathrm{logHeight}\;[p_1, p_2, q_1, q_2] \ge \log 2`$. Bounding the prime-log sum `primeLogCount` on $\{1, 3, -1, -3\}$ over $\mathbb{Q}$ by $\log 3$ (`primeLogCount_fueter_coeffs_le`) and comparing $n \cdot \mathrm{logHeight}(x)$ against `OffLines` (`HeightLe 29 n c x` for odd $n \ge 7$, where $`\mathrm{finrank}_{\mathbb{Q}}\mathbb{Q} + 29 = 30`$) proves `offLines_imp_injectiveFrom` (`OffLines → InjectiveFrom (ack 13 30)`), `offLines_imp_exists_injectiveFrom`, and `offLines_imp_exists_ratInjective` unconditionally. Both `OffLines` itself and the sharper archive cutoff `InjectiveFrom 421` remain open.
- **Lean 4 Kernel Declarations:** `Bounded`, `Exceptional`, `Site`, `Site.Size`, `Site.volume`, `abcSite`, `abcSite_size_iff`, `abcSite_specialises`, `abcSite_bounded_eval_zero_iff`, `PairingUnique`, `RatInjective`, `DegreeTwo`, `fueter_polya_quadratic`, `sector_zero_pi_div_two_iff`, `degreeTwo_imp_pairingUnique`, `primeLogCount`, `primeLogCount_fueter_coeffs_le`, `OffLines`, `InjectiveFrom`, `fueter_fourTerm_offLines`, `fueter_collision_logHeight_ge_log_two`, `offLines_imp_injectiveFrom`, `offLines_imp_exists_injectiveFrom`, `offLines_imp_exists_ratInjective`
- **Executable CI Verification:** [`scripts/verify_height_transfer_and_flags.py`](../scripts/verify_height_transfer_and_flags.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Theory Roadmap Pillar #3: SNC Polydisk Radial Regimes & Conditional Adelic Pluricanonical Capacity (§7)

In [PluricanonicalCapacity.lean](../ArithmeticJets/PluricanonicalCapacity.lean), the three logarithmic radial weight regimes at a full order $m$ boundary pole after angular integration — exponent $0$ (truly unweighted pole density $`\int_r^1 \frac{dt}{t} = -\log r`$), exponent $1$ (borderline single-logarithmic weight $`\int_r^1 \frac{dt}{t(1 - \log t)} = \log(1 - \log r)`$), and exponent $2$ (Carlson–Griffiths Poincaré weight $`c(r) = \int_r^1 \frac{dt}{t(1 - \log t)^2} = 1 - \frac{1}{1 - \log r}`$) — are compared across arbitrary codimension $s$ simple-normal-crossings polydisks $(0, 1]^s$ and coupled conditionally to `Height.logHeight`:

- **Three-Weight Hierarchy & Filter Divergence on $(0, 1]^s$:** Pointwise on $(0, 1]$, $`0 \le c(r) \le \log(1 - \log r) \le -\log r`$ (e.g. $\frac{3}{4}$, $\log 4$, and $3$ at $r = e^{-3}$). Across all $s \ge 1$ and $`r \in (0, 1]^s`$, $`0 \le \prod_{j=1}^s c(r_j) < 1`$ with $`\prod_{j=1}^s c(r_j) > 0 \iff \forall j,\, r_j < 1`$ ($c(1) = 0$). By contrast, holding $`r_j \in (0, 1)`$ fixed for $`j \ne j_0`$ and sending $`r_{j_0} \to 0^+`$ (`nhdsWithin 0 (Set.Ioi 0)`) sends both $`\prod_{j=1}^s \log(1 - \log r_j)`$ and $`\prod_{j=1}^s (-\log r_j)`$ to `Filter.atTop`.
- **Conditional Annulus Submean & Conditional Adelic `Height.logHeight` Comparison:** On any compact away-from-boundary annulus $`[r_{\min}, r_{\max}]^s \subset (0, 1]^s`$, the multi-divisor Poincaré weight lies between $`(1 - \log r_{\min})^{-2s}`$ and $`(1 - \log r_{\max})^{-2s}`$, yielding `cg_submean_annulus_eval_le` *assuming* a submean inequality on the annulus. Over any field $K$ carrying `Height.AdmissibleAbsValues K`, `adelicLogCapacity_smul_eq` proves projective scale-invariance for homogeneous archimedean families $`B_{\mathrm{arch}}`$, and `adelicLogCapacity_sub_logHeight_bounds` / `adelicLogCapacity_rat_puncture` prove the *conditional* height bound: *assuming* $`c_1 \sup_i v(x_i) \le B_{\mathrm{arch}, v}(x) \le c_2 \sup_i v(x_i)`$ at the supplied tuple $x$ (such as $[1 : c]$ on $\mathbb{P}^1(\mathbb{Q})$), `adelicLogCapacity` differs from `Height.logHeight` by at most $`(\#\mathrm{archAbsVal})\max(\lvert\log c_1\rvert, \lvert\log c_2\rvert)`$. Constructing one geometric pluricanonical section-supremum model satisfying those bounds with constants fixed uniformly across all points and tensor powers $m$ remains open.
- **Lean 4 Kernel Declarations:** `unweightedPoleRadial`, `singleLogRadial`, `cgRadial`, `radial_weight_hierarchy`, `unweightedPoleRadial_intervalIntegral`, `singleLogRadial_intervalIntegral`, `cgRadial_intervalIntegral`, `cg_polydisk_bound`, `cg_polydisk_pos_iff`, `cg_polydisk_integral_product`, `singleLog_polydisk_tendsto_atTop`, `unweightedPole_polydisk_tendsto_atTop`, `singleLog_polydisk_unbounded`, `cg_annulus_weight_bounds`, `cg_submean_annulus_eval_le`, `adelicMulCapacity`, `adelicLogCapacity`, `adelicLogCapacity_smul_eq`, `adelicLogCapacity_sub_logHeight_bounds`, `adelicLogCapacity_rat_puncture`
- **Executable CI Verification:** [`scripts/verify_pluricanonical_and_mellin.py`](../scripts/verify_pluricanonical_and_mellin.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Unconditional `BombieriLangHypersurface.SizedDataExist` & cross-archive `BombieriLangConjecture` deductions

In [BombieriLangSizedData.lean](../ArithmeticJets/BombieriLangSizedData.lean), the verbatim specification definitions of `BombieriLangHypersurface` and `BombieriLangConjecture` are preserved side-by-side, the third top-level conjunct `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist` of `BombieriLangHypersurface.Statement` is proved unconditionally for all dimensions $n \ge 0$, and the cross-archive implications from `BombieriLangHypersurface` to `BombieriLangConjecture` are established:

- **Coordinate Transcendence Basis, `PluriForm` One-Dimensionality, & Uniform Size Bounds (`sizedDataExist`):** For any number field $k$ and projective variety $V \subset \mathbb{P}^M_k$ with `IsGeneralType k V.functionField n`, `Field.exists_primitive_element` extracts $\theta \in k$ with $\mathbb{Q}(\theta) = k$ and `V.relevant` supplies $X_b \notin I(V)$ whose affine ratios $`u_i = \mathrm{coord}_i / \mathrm{coord}_b`$ generate `V.functionField` over $k$ (`adjoin_indeterminateValues_some_eq_top`). Extracting a transcendence basis $`t_l = u_{T(l)}`$ (`exists_coord_transcendenceBasis`) yields `AlgebraicIndependent ℚ t` (`algebraicIndependent_rat_iff_base`, proved as an exact $\mathbb{Q}$ vs. $k$ equivalence via integrality of $`k[X]`$ over $`\mathbb{Q}[X]`$), induces a $`k(V)`$-basis $`l \mapsto d t_l`$ of $`\Omega_{k(V)/k}`$ (`kaehlerBasisOfTranscendenceBasis`), spans `⋀[k(V)]^n Ω[k(V)⁄k]` by `wedgeD k n t` (`wedgeD_span_eq_top`) and `PluriForm k V.functionField n m` by `(dt₁ ∧ ⋯ ∧ dt_n)^{⊗ m}` (`pluriForm_eq_smul_tprod_wedgeD`), and normalizes the general-type pluricanonical tuple into `BigDivisorial k m t f`. Denominator clearing across $\mathbb{Q}[t]$-relations (`exists_algOfSize_of_isAlgebraic`) and subfield closure of $\mathbb{Z}[w]$-quotients (`exists_quotOfSize_of_primitive_and_relevant`) produce a uniform threshold $g_0$ above which `V.M + m ≤ g`, `∀ o, AlgOfSize g t (w o)`, `∀ i, QuotOfSize g w (f i)`, and `BigDivisorial k m t f` all hold, reducing `BombieriLangHypersurface.Statement` to `WithForms ∧ FromEquations` (`bombieriLangHypersurface_statement_iff`).
- **Cross-Archive `BombieriLangHypersurface` $\to$ `BombieriLangConjecture` Bridges:** Combining our unconditional `sizedDataExist` with either `DivisorialModels.OneHypersurface G` (`bombieriLang_of_oneHypersurface`, in particular `bombieriLang_of_withForms`) or `ProjectiveHeights.OneHypersurfaceOver G` (`bombieriLang_of_oneHypersurfaceOver`, in particular `bombieriLang_of_fromEquations`) at $`d = [F : \mathbb{Q}]`$ and $`D = \lvert\mathrm{discr}(F)\rvert`$ maps the resulting homogeneous integer polynomial $\Psi \notin I(V)$ via `Int.castRingHom k` (`pointsNotDense_of_int_hypersurface`) to prove `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. Conversely, under `AlgebraicIndependent ℚ t` and `∀ o, AlgOfSize g t (w o)`, `isTranscendenceBasis_of_algOfSize_coords` recovers `IsTranscendenceBasis k t`, proving `ProjectiveHeights.GeneralOver G → BombieriLangWith G` (`bombieriLangWith_of_generalOver`), growth monotonicity (`bombieriLangWith_mono`), `fromEquations_imp_bombieriLang_and_with`, and `bombieriLangBound_of_withForms_and_generalOver`.
- **Lean 4 Kernel Declarations:** `SizedDataExist`, `OneHypersurface`, `GeneralOver`, `OneHypersurfaceOver`, `PointsNotDense`, `BombieriLang`, `BombieriLangWith`, `BombieriLangBound`, `polySizeThreshold`, `adjoin_indeterminateValues_some_eq_top`, `exists_coord_transcendenceBasis`, `algebraicIndependent_rat_iff_base`, `exists_algOfSize_of_isAlgebraic`, `exists_quotOfSize_of_primitive_and_relevant`, `wedgeD_span_eq_top`, `pluriForm_eq_smul_tprod_wedgeD`, `sizedDataExist`, `bombieriLangHypersurface_statement_iff`, `pointsNotDense_of_int_hypersurface`, `bombieriLang_of_oneHypersurface`, `bombieriLang_of_withForms`, `bombieriLang_of_oneHypersurfaceOver`, `bombieriLang_of_fromEquations`, `isTranscendenceBasis_of_algOfSize_coords`, `bombieriLangWith_of_generalOver`, `bombieriLangWith_mono`, `fromEquations_imp_bombieriLang_and_with`, `bombieriLangBound_of_withForms_and_generalOver`
- **Executable CI Verification:** [`scripts/verify_bombieri_lang_sized_data.py`](../scripts/verify_bombieri_lang_sized_data.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)

---

## Theory Roadmap Pillar #4: Mellin–Landau Positivity, Sparse Hölder-Strip Sampling, & Bohr Means (§§5–6)

In [MellinLandau.lean](../ArithmeticJets/MellinLandau.lean), four analytic building blocks linking the weighted LCM profile `weighted_log_lcm` to Dedekind/Riemann zeta zeros are formalized:

- **Exact Mellin–LCM Ramp Transform & Zeta Link:** For all $s > 0$ and $a > 0$, $`\int_a^\infty (t^2 - a^2) t^{-s - 3}\,dt = \frac{2}{s(s + 2)} a^{-s}`$, and for $s > 1$ summing termwise against the von Mangoldt function recovers $`\sum_{n \ge 0} \Lambda(n)\int_n^\infty (t^2 - n^2)t^{-s - 3}\,dt = \frac{2}{s(s + 2)}\bigl(-\frac{\zeta'(s)}{\zeta(s)}\bigr)`$ in $\mathbb{C}$.
- **Landau Positivity on the Domain of Integrability:** For any nonnegative kernel $F \ge 0$, wherever the respective Bochner integrals converge (`IntegrableOn`), the `[1, ∞)`-supported Mellin integral $`\sigma \mapsto \int_1^\infty F(t)t^{-\sigma}\,dt`$ is nonincreasing, the half-line Mellin integral $`M(\sigma) = \int_0^\infty F(t)t^{-\sigma}\,dt`$ satisfies midpoint log-convexity $`M((\sigma_1 + \sigma_2)/2)^2 \le M(\sigma_1)M(\sigma_2)`$, and off-axis cosine oscillations satisfy $`\lvert\int_0^\infty F(t)t^{-\sigma}\cos(\tau\log t)\,dt\rvert \le M(\sigma)`$.
- **Local Sparse Hölder-Strip Sampling & Bohr Orthogonality:** Along $`x_k = \frac{A}{2}\log k`$ ($A > 0, k \ge 1$), local Hölder control $`\lvert Z(x + h) - Z(x)\rvert \le C e^{b x}\sqrt{h}`$ restricted to $`x \ge 0`$ and $`0 \le h \le A / 2`$ forces $`\lvert Z(x) - Z(x_k)\rvert \le C\sqrt{A/2}\,e^{(b - 1/A)x_k}`$ on $`[x_k, x_{k+1}]`$ (strictly positive exponent gain $1/A > 0$). Symmetric Bohr cosine means $`\frac{1}{2T}\int_{-T}^T \cos(\delta x)\,dx`$ equal $1$ at $\delta = 0$ and $\frac{\sin(\delta T)}{\delta T}$ ($`\le \frac{1}{T\lvert\delta\rvert} \to 0`$) for $\delta \ne 0$, extracting individual critical-line trigonometric amplitudes with explicit $O(1/T)$ error.
- **Lean 4 Kernel Declarations:** `rampMellinPrimitive`, `rampMellinPrimitive_hasDerivAt`, `ramp_mellin_integrableOn`, `ramp_mellin_integral`, `ramp_mellin_integral_nat`, `ramp_mellin_vonMangoldt_eq_neg_logDeriv_zeta`, `mellinIciOne`, `mellinIoiZero`, `mellin_antitone`, `mellin_midpoint_log_convex`, `mellin_offaxis_le`, `sparseLogGrid`, `sparseLogGrid_step_le`, `holder_strip_sampling`, `bohrMean`, `bohr_mean_cos`, `bohr_mean_tendsto`, `bohr_trig_poly_amplitude_error`
- **Executable CI Verification:** [`scripts/verify_pluricanonical_and_mellin.py`](../scripts/verify_pluricanonical_and_mellin.py) via [`scripts/verify_achievements.py`](../scripts/verify_achievements.py)
