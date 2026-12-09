# No-go constraints for an arithmetic derivative

This catalogue lists the obstructions that a candidate arithmetic derivative on $\mathbb{Z}$ must evade, with the exact hypotheses under which each one is proved in Lean. Every statement below is `sorry`-free in [NoGoObstructions.lean](../ArithmeticJets/NoGoObstructions.lean) or [GateFourObstructions.lean](../ArithmeticJets/GateFourObstructions.lean), and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The executable replay is [verify_no_go_obstructions.py](../scripts/verify_no_go_obstructions.py).

## Notation

- The Wronskian of $D$ is $W_D(a,c) = c\,D(a) - a\,D(c)$ (`wronskian` on a ring, `natWronskian` for $D : \mathbb{N} \to \mathbb{Z}$).
- $D$ has **height exponent** $\theta$ if some $K$ gives $\lvert W_D(a,c) \rvert \le K\,a\,c^{1+\theta}$ for all coprime $1 \le a < c$ (`HasHeightExponent`). Larger $\theta$ is weaker (`HasHeightExponent.mono`).
- If also $abc/\mathrm{rad}(abc) \mid W_D(a,c)$ and $W_D(a,c) \ne 0$, then $c^{1-\theta} \ll \mathrm{rad}(abc)$. The inequality is empty at $\theta = 1$.
- A **logarithmic derivative** on a field satisfies $\ell(xy) = \ell(x) + \ell(y)$ for nonzero $x, y$ (`IsLogDeriv`). A **place** is an additive valuation $w$ with $w\rvert_{\mathbb{Q}} = m \cdot v_p$ (`RestrictsTo w p m`).

## 1. Leibniz and additivity

| Statement | Lean |
| --- | --- |
| Every derivation $\mathbb{Z} \to M$ over $\mathbb{Z}$ is zero. | `derivation_int_eq_zero` |
| Every additive map $\mathbb{Z} \to \mathbb{Z}$ obeying the Leibniz rule is zero. | `additive_leibniz_int_eq_zero` |
| Every additive map $\mathbb{Z} \to \mathbb{Z}$ has $W \equiv 0$. | `wronskian_eq_zero_of_additive` |

**Evasion:** a useful candidate cannot be additive on $\mathbb{Z}$. Changing only the codomain does not help, because $W \equiv 0$ already for additive maps.

## 2. Buium derivations and the $q = 1$ jet

| Statement | Lean |
| --- | --- |
| $\delta_2(n) = (n - n^2)/2 = -\frac{d}{dq}[n]_q$ at $q = 1$. | `buiumDeriv_two_eq_neg_qDeriv` |
| $2\,W_{\delta_2}(a,c) = abc$ whenever $a + b = c$. | `two_mul_wronskian_buiumDeriv_two_int` |
| For odd $q$, $q^e \mid W_{\delta_2}(a,c)$ if and only if $q^e \mid abc$. | `buium_two_wronskian_dvd_iff_of_odd` |
| $\delta_2$ has exponent $\theta = 1$ and no exponent $\theta < 1$. | `buium_two_hasHeightExponent_one`, `buium_two_not_hasHeightExponent_of_lt_one` |
| $p\,W_{\delta_p}(a,c) = ac\,(c^{p-1} - a^{p-1})$. | `prime_mul_wronskian_buiumDeriv` |
| $\delta_p$ has exponent $p - 1$ and no exponent below $p - 1$. | `buium_hasHeightExponent_pred`, `buium_not_hasHeightExponent_of_lt` |

**Evasion:** the $q = 1$ jet carries no radical information (its Wronskian is $abc/2$ identically), and every single-prime Buium derivation has $\theta \ge 1$.

## 3. Congruence-preserving jets and the degree barrier

| Statement | Lean |
| --- | --- |
| $\binom{x+p}{k} \equiv \binom{x}{k}$ modulo $p$ for $k < p$. | `choose_add_prime_modEq` |
| A function equal on $\{0, \dots, N\}$ to a polynomial of degree less than $r \le p$ is $p$-periodic modulo $p$ on that window. | `newtonPoly_add_prime_dvd`, `window_poly_add_prime_dvd` |
| $\delta_p(x + p) \equiv \delta_p(x) + 1$ modulo $p$. | `buiumDeriv_add_prime_sub` |
| A function congruent to $\delta_p$ modulo $p$ on a window of length at least $p$ is not $p$-periodic modulo $p$ there. | `hasBuiumDefect_of_modEq_buium` |
| A window polynomial of degree less than $r$ with this defect at every prime $p \mid m$ has every prime factor of $m$ below $r$. | `degree_barrier`, `prime_factor_lt_of_buium_defects` |
| Under the hypotheses of `finite_interval_polynomial_rigidity` (periods $p^k$ modulo small primes, height $H$ with $(2P_0^{k+1} + 1)H < 2^{P_0/6}$), such a function has $P^+(m) < 2P_0^{k+1}$. | `rigidity_collision` |

**Evasion:** a jet that reproduces $\delta_p$ modulo $p$ at every prime of a triple has to be a polynomial of large degree on long windows, which the finite rigidity theorem forbids at small height. It must grow, or fail the period hypotheses.

## 4. Perfect rings

| Statement | Lean |
| --- | --- |
| In characteristic $p$ with surjective Frobenius, every derivation vanishes. | `derivation_eq_zero_of_frobenius_surjective` |
| In the same setting the Kähler differentials vanish. | `kaehler_subsingleton_of_frobenius_surjective` |
| On $`\mathbb{F}_p[Q^{\mathbb{Q}_{\ge 0}}]`$: no derivations, no differentials, and $I^k = I$ for radical $I$. On $`\mathbb{F}_p[X]`$: $(X)^2 \ne (X)$ and $d/dX \ne 0$. | `nnrat_monoidAlgebra_derivation_eq_zero`, `nnrat_monoidAlgebra_kaehler_subsingleton`, `perfect_monoid_collapse`, `polynomial_derivative_ne_zero` |

**Evasion:** a perfect special fibre carries no conormal or differential information. This says nothing about a mixed-characteristic lift.

## 5. Depth one and the Wronskian kernel line

| Statement | Lean |
| --- | --- |
| In the cusp ring and in the depth-one local ring $(\mathbb{Q} + (X, Y)^2)_{(X, Y)^2}$, compatible jet data fail $abc \mid W$. | `depth_one_wronskian_failure` |
| On the jet-value lattice $\{A \mid u,\ C \mid v,\ B \mid v - u\}$ with pairwise coprime cores dividing $a, b, c$, every Wronskian is divisible by $ABC$. | `wronskian_dvd_of_inJetLattice` |
| For coprime $a, c$ the value $ABC$ is attained, so the image is exactly $ABC\,\mathbb{Z}$. | `exists_inJetLattice_wronskian_eq`, `inJetLattice_wronskian_iff` |
| The lattice points with $W = 0$ are exactly the additive jets $t(a, c)$. | `inJetLattice_ker_iff` |

**Evasion:** divisibility alone pins $W$ to $ABC\,\mathbb{Z}$ and no further. Any gain must come from a height bound on the chosen lattice point, and the divisibility constraint does nothing to keep that point off the kernel line.

## 6. Polynomial jets and the evasion disjunction

| Statement | Lean |
| --- | --- |
| For $P \in \mathbb{Z}[X]$ with $P(0) = 0$, $abc \mid c\,P(a) - a\,P(c)$ on pairwise coprime triples. | `abc_dvd_poly_wronskian` |
| If $d\,D(n) = P(n)$ with $d \ne 0$, $P \in \mathbb{Z}[X]$ and $D(0) = 0$, any exponent $\theta < 1$ forces $W \equiv 0$. | `polyJet_degenerate_of_hasHeightExponent` |
| The same holds for $D(n) = P(n)$ with $P \in \mathbb{Q}[X]$. | `ratPolyJet_degenerate_of_hasHeightExponent` |
| If $D : \mathbb{N} \to \mathbb{Z}$ has $D(0) = 0$, $p \mid D(n + p^k) - D(n)$ for all primes $p$, and $\log(1 + \lvert D(n) \rvert) = o(n^{1/(k(k+1))})$, then $\theta < 1$ forces $W \equiv 0$. | `evasion_disjunction` |
| A nondegenerate $D$ with $\theta < 1$ has $D(0) \ne 0$, or breaks $p^k$-periodicity modulo some prime, or is not of that subexponential growth. | `evasion_disjunction_of_nondegenerate` |

**Evasion:** a nondegenerate candidate with $\theta < 1$ and $D(0) = 0$ is neither additive nor polynomial on $\mathbb{N}$, and must either break the square-period congruences, grow faster than $\exp(\varepsilon\,n^{1/(k(k+1))})$ along a subsequence, or leave $\mathbb{Z}$-valued maps on $\mathbb{N}$ (for example by taking values in an extension or living on a higher-depth object).

## 7. Gate 4: finite extensions

| Statement | Lean |
| --- | --- |
| A root of $T^e + pT + p$ has $e\,\ell(\alpha) = \ell(p) + \ell(1 + \alpha)$. | `eisenstein_logDeriv_identity` |
| At a place with $w(\alpha) = 1$ and $w\rvert_{\mathbb{Q}} = e \cdot v_p$, $e = p^r$, $r \ge 1$: $w(e\alpha^{e-1} + p) = e$. | `eisenstein_derivative_val` |
| If $w(\ell(\alpha)) \ge -1 - e$, then $w(\ell(p) + \ell(1 + \alpha)) \ge (r - 1)e - 1$. | `eisenstein_unit_cancellation` |
| If moreover $\ell(1 + \alpha) = 0$ and $\ell(p) = \lambda \in \mathbb{Q}^\times$, then $v_p(\lambda) \ge r - 1$. | `eisenstein_val_bound` |
| A tower of such places over all $r \ge 1$ forces $\ell_{\mathbb{Q}}(p) = 0$; towers at every prime force $\ell_{\mathbb{Q}} = 0$ on $\mathbb{Q}^\times$. | `prime_eq_zero_of_eisenstein_tower`, `rat_logDeriv_eq_zero_of_primes`, `rat_logDeriv_eq_zero_of_eisenstein_towers` |
| Imposing $D(1 + \alpha) = D(\alpha)$ for $D(x) = x\,\ell(x)$ forces $\ell(1 + \alpha)\,f'(\alpha) = -p\,\ell(p)$. | `unit_logDeriv_mul_derivative`, `unit_logDeriv_mul_z` |
| At a complex root with $p \ge 2$ and $e \ge 2p$, $\lvert \ell(1 + \alpha) \rvert \le 3\lvert \ell(p) \rvert$. | `archimedean_unit_bound`, `archimedean_logDeriv_unit_bound` |
| For $T^6 + 3T + 3$ at $t = -6/5$: $5^6 f(t + 17Y) = 17^2 G(Y)$ with $G \equiv 2(5 + 2Y^2)$ modulo $17$, and $5 + 2Y^2$ has no root in $\mathbb{F}_{17}$. | `sextic_values`, `sextic_scaled_identity`, `sextic_scaled_reduction`, `sextic_derivative_identity`, `sextic_reduction_no_root` |
| At a place with $w\rvert_{\mathbb{Q}} = v_{17}$ and $w(Y) \ge 0$: $w(Y) = 0$ and $w(f'(\alpha)) = 1$, so $w(\ell(1 + \alpha)) = -1$ when $v_{17}(\ell(3)) = 0$. | `sextic_place`, `sextic_forbidden_pole` |

**Scope:** that these places exist (Eisenstein total ramification with $`\mathbb{Z}_p[\alpha]`$ the full local ring, and the Hensel lift of a root of $5 + 2Y^2$ to the unramified quadratic extension of $`\mathbb{Q}_{17}`$) is classical and enters only as hypotheses on $w$.

**Evasion:** a fixed rational weight with valuation-only local budgets cannot extend compatibly through Eisenstein towers. A surviving candidate needs a degree-dependent allowance, a global averaged bound, a weight that varies with the extension, or a controlled defect in the unit identity.
