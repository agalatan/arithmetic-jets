# Testing arithmetic derivatives

The objective is a uniform height inequality with an independently bounded error. Start with one candidate per [tracking issue](../.github/ISSUE_TEMPLATE/derivative-candidate.md). Give the formula, what varies with the triple, the metric and its normalization. Run the finite screen before further formalization. New standalone bridges and reductions need an identified candidate and a specific dependency.

## The function-field control

[HeightControl.lean](../ArithmeticJets/HeightControl.lean) extracts the argument in [Mathlib's Mason–Stothers proof](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/NumberTheory/FLT/MasonStothers.lean). Work in a Euclidean domain with normalized factorization. The height $h$ is nonnegative on nonzero elements and additive on their products. A nonzero difference of terms, each zero or of height at most $M$, has height at most $M+\tau$.

For a primitive triple $a+b=c$ with $abc\ne0$, put $H=\max(h(a),h(b),h(c))$ and $W(x,y)=yD(x)-xD(y)$. Require a **nonzero** $W(a,c)$. The zero operator shows why this input is essential. The three operator conditions in `HeightControl.Test` are local to the triple.

1. The identities $W(a,c)=W(a,b)=W(c,b)$ give three presentations of one determinant.
2. At each input $x$, require $x/\mathrm{rad}(x)\mid D(x)$. Equivalently the logarithmic derivative has at most simple poles on the prime support of $x$ and no other finite poles.
3. For nonzero $D(x)$ require $h(D(x))\le h(x)+B$.

By coprimality the three cores divide $W$ jointly. Each presentation bounds $h(W)$ by the sum of two input heights plus $B+\tau$. Use the presentation omitting a largest input to obtain

$$
H\le h(\mathrm{rad}(abc))+B+\tau .
$$

This is `HeightControl.Test.abc`. On $k[t]$ take degree, formal differentiation, $B=-1$ and $\tau=0$. Coprimality makes nonvanishing equivalent to at least one of $a',b'$ being nonzero. This gives the sharp one-degree saving over every field outside the inseparable case. The characteristic-zero `mason_stothers` theorem uses this proof.

On positive integers take $h(x)=\log|x|$, $\tau=\log 2$, and allow $D$ to vary with the triple. If $B=\eta H+C$ with $\eta<1$, the Lean theorem `integer_bound` gives

$$
c\le (2e^C)^{1/(1-\eta)}\,\mathrm{rad}(abc)^{1/(1-\eta)}.
$$

Thus the loss budget for exponent $1+\varepsilon$ is $\eta=\varepsilon/(1+\varepsilon)$. Uniformity of $C$ over triples is essential. A bound for the determinant itself also suffices. For $R=\mathrm{rad}(abc)$ the core lower bound reads

$$
\frac{c}{R}\le \frac{|W(a,c)|}{ab}.
$$

## Five review gates

| Gate | Required evidence |
| --- | --- |
| Wronskian | Check identities, the nonzero witness and the polynomial control. Quantify any defect in replacing one presentation by another. |
| Simple poles | Give every finite valuation bound, including primes dividing denominators and any bad set. |
| Height | Prove a uniform upper bound and state its exponent, constant, metric and normalization costs. An exact computation of the desired minimum alone leaves this open. |
| Extensions | Compare the construction under finite extensions. Specify normalized local degrees, the different and the resulting discriminant term. |
| Frobenius | Give compatible unramified actions and specify ramified behavior. Explain how the construction sees a conjugacy class if that is claimed. |

The last two are research requirements for a proposed common theory. The conditional rational bound above uses only the first three. In the archived Vojta statement, the bounded-degree alternative uses $\log|\mathrm{disc}(F)|/[F:\mathbb Q]+O(1)$ with coefficient one. Its unbounded-degree alternative allows a degree-dependent logarithmic factor. The archived height-transfer site uses derivations over $\mathbb Q$ of a function field. The point-height definition allows different local disc parameters at different places. These statements motivate tests but do not determine the hidden construction.

## Obstructions a candidate has to evade

- **One operator on every triple.** The equation $W(1,n+1)=W(1,n)$ alone gives $D(n+1)=D(n)+D(1)$. Induction forces $D(n)=nD(1)$ for all positive integers. Hence every Wronskian is zero. See `one_branch_linear` and `no_fixed_scalar`. The same induction works for a fixed module-valued operator. Changing the codomain alone cannot repair this identity.
- **Ordinary derivations.** Additivity on $\mathbb Z$ gives $D(n)=nD(1)$ and Leibniz forces $D(1)=0$.
- **Global small scalar jets.** An integer jet satisfies the square-period congruences $p\mid D(n+p^2)-D(n)$. [Sharp rigidity](../ArithmeticJets/PrimorialRecurrence.lean) forces a rational polynomial on the naturals if the limsup of $\log(1+|D(n)|)/\sqrt n$ is below one. [The endpoint](../ArithmeticJets/SquareEndpoint.lean) has nonpolynomial examples for the square-period condition. Under $|D(n)|\ll n^{1+\eta}$ with $\eta<1$, polynomiality and $D(0)=0$ force linearity. This argument requires a single global growth estimate.
- **Unrestricted three-site fitting.** [Exact global attainment](../ArithmeticJets/GlobalWronskian.lean) and [the minimax formula](../ArithmeticJets/RationalAbc.lean) compute the best error as $ab/(2R)$. Bounding this quantity by substituting its value spends the original abc estimate.
- **Perfect special fibers.** In a perfect ring of characteristic $p$, every radical ideal satisfies $I^2=I$. [The Frobenius obstruction](../ArithmeticJets/ContinuousFrobeniusNoGo.lean) kills ordinary conormal information there. This does not imply the same statement for a mixed-characteristic lift.

## Candidate 1 · The first q-integer variation

[Issue #302](https://github.com/agalatan/arithmetic-jets/issues/302). Let $`F_n(z)=V(z)[n]_{u(z)}`$ with $V(0)=u(0)=1$. If $u(z)=1+\lambda z^k+O(z^{k+1})$ has its first nonconstant term at $k$, the coefficient of $z^k$ in $F_n$ is

$$
D(n)=n[z^k]V+\lambda\binom n2,\qquad
W(a,c)=-\lambda abc/2.
$$

The common unit cancels. Integrality forces $\lambda=D(2)-2D(1)\in\mathbb Z$. The normalized cost is at least $c/2$, and the identity fails since $D(c)-D(a)-D(b)=\lambda ab$. The simple-pole condition holds because $\mathrm{rad}(n)$ contains 2 whenever $n$ is even. This rules out the first moving coefficient of the entire stated family. It leaves non-scalar cyclotomic data open.

## Candidate 2 · Simultaneous lifts with an archimedean weight

[Issue #303](https://github.com/agalatan/arithmetic-jets/issues/303). On $\mathbb Z$ each unital endomorphism is the identity. Its associated $\delta_p(n)=(n-n^p)/p$ satisfies the jet congruences, but $\delta_p(a)+\delta_p(b)-\delta_p(c)>0$ on positive triples and $|\delta_p(n)|\sim n^p/p$ for fixed $p$. More precisely,

$$
\frac{|W(a,c)|}{ab}=\frac{c}{p}\sum_{j=0}^{p-2}c^{p-2-j}a^j
\ge \frac{p-1}{p}c\ge c/2.
$$

The prime 2 attains the minimum over **all** primes. Weighting by $1/p$ at infinity while paying the compensating factor $p$ at the finite place gives the same product. More generally a common rational scalar cannot improve a product-formula estimate when all its places are charged. The scan also tests the entire vector of lifts with norm $\sup_p 2^{4-p^2}|W_p|/(ab)$. This norm is finite and dominates the coordinate at 2. For $B$ the bit length of $c$, any $p>B$ with $p\ge3$ contributes at most $2^{4-p^2+B(p-1)}<1$. Thus a finite maximum computes the full norm exactly. On the first large example the maximizing prime is 11. More generally **any fixed norm with one continuous nonzero coordinate projection** on this space fails the subpower target. That coordinate alone forces a positive constant times $c$. A quotient killing the projections or a triple-dependent metric needs a separate analysis.

## Candidate 3 · A lattice chosen from the triple

[Issue #304](https://github.com/agalatan/arithmetic-jets/issues/304). In the free lattice on primes dividing $abc$, take the vector $d(n)$ with coordinates $v_p(n)n/p$ for $p\mid n$ and zero otherwise. Form the quotient by the saturation of the line generated by $d(a)+d(b)-d(c)$. Its integral dual consists of prime weights $\psi$ additive on this triple. Set $D_\psi(n)=\langle\psi,d(n)\rangle$. This is the repository's [Pasten derivative](../ArithmeticJets/PastenLogDerivativeAbc.lean).

Write $A,B,C$ for the gcds of the coordinates of $d(a),d(b),d(c)$ with the empty gcd set to zero. Disjoint support and Bézout give the exact projected lattice

$$
U\in A\mathbb Z,\quad V\in B\mathbb Z,\quad U+V\in C\mathbb Z,
\qquad (x,y)=(bU,aV).
$$

[The Lean theorem](../ArithmeticJets/PastenImage.lean) `step_dvd_iff` computes all values of $y-x$ as $s\mathbb Z$ where

$$
s=\frac{\gcd(cAB,bAC,aBC)}{\gcd(A,B,C)} .
$$

Indeed the two-row minors give the numerator. The relation row has content $\gcd(A,B,C)$. Dividing its elementary syzygies by that content gives the reverse inclusion. At $(1,1,2)$ the image is zero. For $c\ge3$ it is nonzero.

Use the norm on the image given by $M=\max(|x|,|y|)/(ab)$. This equals the maximum of the three relative derivative sizes since $(U+V)/c$ is a convex combination of $U/a$ and $V/b$. Let $M_\ast$ be its minimum off $x=y$. It is a projected norm and gives no bound on the size of the original prime weights. The exact inequalities are

$$
c/R\le s/(ab)\le 2M_\ast.
$$

A shortest vector need not minimize the determinant. At $(2,3,5)$ the step is 1, but a shortest vector is $(0,-2)$ and has determinant of absolute value 2. At $(2,6436341,6436343)$ a shortest vector gives $U=431$, $V=-1367023716$, $2M_\ast=431$ and $s/(ab)=6436343/15042$.

**What the metric can still hide.** For $a,b>1$ let $k$ be the least common multiple of $A/\gcd(A,a)$, $B/\gcd(B,b)$ and $C/\gcd(C,c)$. The lattice contains $(kab,kab)$. Start with determinant $s$ and translate to put the midpoint within $kab/2$ of zero. This proves

$$
2M_\ast\le s/(ab)+k .
$$

Each quotient in $k$ divides every corresponding prime exponent, so $k\le (\log_2 c)^3$. Thus choosing a shortest projected vector is computationally tractable. The uniform estimate for the step remains the hard part. For $a=1<b$ the exact metric cost is $2s/(ab)$.

### How much the lattice loses

Here is a paper consequence of the Lean image formula. For $n>1$ define

$$
P_n=\prod_{p\mid n,\ p\mid v_p(n)} p,\qquad
r_n=\mathrm{rad}(n)/P_n,\qquad
L_n=\gcd_{p\mid n}\frac{v_p(n)}{\gcd(p,v_p(n))}.
$$

The rational numbers $v_p(n)/p$ have pairwise coprime reduced denominators. Their additive span is $(L_n/r_n)\mathbb Z$. Indeed, clearing denominators by $r_n$, a prime dividing $r_n$ is absent from the corresponding cleared numerator, and at every other prime the gcd is unchanged. Hence $A=aL_a/r_a$ and likewise for $B,C$. In particular $L_a=A/\gcd(A,a)$.

For $a,b>1$ put $g=\gcd(A,B,C)$ and $k=\mathrm{lcm}(L_a,L_b,L_c)$. Then

$$
\frac{s}{abc/R}=P_aP_bP_c\,J,\qquad
J=\frac{L_aL_bL_c}{kg},\qquad 1\le J\le (\log_2 c)^2 .
$$

To see this, divide the three minors by $ABC$. The resulting fractions are $r_n/L_n$ in some order. Their gcd is $1/k$ since the $r_n$ are pairwise coprime and each is coprime to its own $L_n$. At each prime, at most one of the three factors $n/r_n$ can increase the valuation of $L_n$ in passing to $A,B,C$. Thus the valuation of $g$ is at most the median of the three valuations of $L_n$. The valuation of $k$ is their maximum. This proves integrality of $J$, and $k\ge\max L_n$ gives the upper bound. When $a=1<b$, take $P_1=1$ and $J=L_bL_c/\gcd(B,C)$ instead, directly from $s=\mathrm{lcm}(B,C)$. The same bounds hold by coprimality of $b,c$.

**Sharp order of the worst loss.** Over primitive triples with $3\le c\le X$, the maximum of $\log(s/(abc/R))$ has order $\sqrt{\log X}$. For an elementary proof write $\theta(y)=\sum_{p\le y}\log p$. The primes in $(m,2m]$ divide the central binomial coefficient, so dyadic summation gives $\theta(y)\le4y\log 2$. Conversely $\binom{2m}{m}\ge 4^m/(2m+1)$ divides the least common multiple of the first $2m$ integers, because each prime power contributes at most one to its valuation in the factorial difference. Prime powers of exponent at least two contribute at most $\sqrt{2m}\log(2m)$ to the logarithm of that lcm. Thus $\theta(y)$ is bounded below by a positive multiple of $y$ for large $y$.

Split the primes of $P_aP_bP_c$ at $y=\sqrt{\log X}$. Those above $y$ occur to exponent at least $p$ in $abc$, giving

$$
\log(P_aP_bP_c)\le \theta(y)+3\log(X)/y .
$$

For the reverse bound take $a=1$, $b=\prod_{p\le y}p^p$, $c=b+1$, now with $y=\sqrt{\log X}/3$. Then $\log b\le y\theta(y)$ gives $c\le X$ for large $X$, and $\log P_b=\theta(y)$. This proves both orders. The loss is subpower but exceeds every fixed power of $\log X$ along a sequence. This is a relative loss on the determinant. It gives no independent upper bound for $c/R$.

### Extension obstruction for valuation-only weights

Consider a fixed scalar logarithmic derivative on the rationals, for instance one selected by a triple. Suppose that for each number field $K$ it extends to a group homomorphism $\ell_K:K^\times\to (K,+)$ agreeing on rational inputs, zero on global units, and satisfying

$$
v_{\mathfrak p}(\ell_K(x))\ge -1-v_{\mathfrak p}(\mathfrak D_{K/\mathbb Q})
$$

at every prime dividing an integral input $x$, with the local uniformizer of valuation one. **Then the rational logarithmic derivative is zero.** This only uses compatibility from the base field. It needs no compatibility between different choices of $K$.

Fix a prime $p$, set $e=p^r$ for any positive integer $r$ and take $K=\mathbb Q(\alpha)$ with

$$
f(T)=T^e+pT+p,\qquad f(\alpha)=0 .
$$

By Eisenstein the completion at $p$ is totally ramified with uniformizer $\alpha$ and integer ring $\mathbb Z_p[\alpha]$. The local different is generated by $f'(\alpha)=e\alpha^{e-1}+p$. The two terms have valuations $re+e-1$ and $e$, so the different exponent is exactly $e$. See Sutherland's [Theorem 11.5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes11.pdf) and [Proposition 12.23](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf).

Since $f(-1)=(-1)^e$, the algebraic integer $1+\alpha$ is a global unit. The identity $\alpha^e=-p(1+\alpha)$ now gives $e\ell_K(\alpha)=\ell_{\mathbb Q}(p)$. If the right side is nonzero, its rational valuation $t$ satisfies

$$
e(t-r)\ge -1-e,\qquad t\ge r-1.
$$

This is impossible for all $r$. Each rational prime is therefore killed, and so is the sign. The same proof tolerates any fixed multiple of the different in the local budget. It does not cover an additional degree-dependent allowance, a global averaged bound in place of the local inequality, or a construction that detects units.

There is a concrete test for a replacement. Without the unit-vanishing hypothesis the same tower forces

$$
v_{\mathfrak p}\big(\ell_K(1+\alpha)+\ell_{\mathbb Q}(p)\big)\ge (r-1)e-1 .
$$

This prescribes a unit value to increasing precision for any nonzero rational input at $p$. It is a necessary local cancellation, independent of the archimedean norm.

### Testing a unit contribution

Try to enforce the additional identity $D(1+\alpha)=D(\alpha)$ with $D(x)=x\ell_K(x)$. Allow any multiple $e\ge2p$ of $p$ in the same polynomial. The preceding local different computation still applies with $r=v_p(e)$. Put $u=1+\alpha$ and $\lambda=\ell_{\mathbb Q}(p)$. Differentiating the multiplicative relation and imposing that single additive identity **forces**

$$
\ell_K(\alpha)=\frac{u\lambda}{1+(e-1)u},\qquad
\ell_K(u)=\frac{\alpha\lambda}{1+(e-1)u}
          =-\frac{p\lambda}{f'(\alpha)} .
$$

Indeed $e\ell_K(\alpha)=\lambda+\ell_K(u)$ and $u\ell_K(u)=\alpha\ell_K(\alpha)$. At $p$, both values meet the simple-pole plus different budget if $v_p(\lambda)\ge-1$. The unit value has valuation at least $-e$ and the uniformizer value at least $-e-1$.

At **every complex embedding** write $z=1+(e-1)u$. If $|z|<1/2$ then $\mathrm{Re}(u)<0$ and $|\alpha|>1$. Thus $|u|=|\alpha|^e/p>1/p$, contradicting $(e-1)|u|<3/2$ since $e\ge2p$. Consequently

$$
|\ell_K(u)|\le \left(2+\frac{3}{e-1}\right)|\lambda|\le3|\lambda|,
\qquad |\ell_K(\alpha)|\le4|\lambda|/e .
$$

Here we used $|\alpha|\le 1+|u|$ and $u=(z-1)/(e-1)$.

**A new pole at 17.** Take $p=3$, $e=6$, $\lambda=1/3$. For $t=-6/5$ one has $f(t)=129\cdot17^2/5^6$ and $f'(t)=-129\cdot17^2/5^5$. Thus

$$
17^{-2}f(t+17Y)\equiv 5+2Y^2\quad (\mathrm{mod}\ 17).
$$

The quadratic is irreducible and separable over $\mathbb F_{17}$. A root lifts by Hensel in the unramified quadratic extension of $\mathbb Q_{17}$. This embeds $K$ with $\alpha=t+17Y$ at a place with different exponent zero. Both $\alpha$ and $u$ are units there. The simple root of the scaled polynomial gives $v_{17}(f'(\alpha))=1$, so $\ell_K(u)=-1/f'(\alpha)$ has a forbidden pole. The derivative of the defining polynomial controls the order generated by $\alpha$. At 17 that order is smaller than the full local integer ring. This example rules out enforcing that extra identity for this rational weight with the field different as the only correction. It does not exclude other triple-dependent choices.

### A stronger obstruction in degree two

The sextic calculation suggests testing what happens when the defining order has arbitrarily large index at a split prime. This gives a paper obstruction even if **units may have nonzero derivatives**. It needs no archimedean estimate and no wild ramification.

Suppose a fixed homomorphism $\ell_{\mathbb Q}:\mathbb Q^\times\to(\mathbb Q,+)$ admits extensions to group homomorphisms $\ell_K:K^\times\to(K,+)$ agreeing on rational inputs. For each integer $A\ge5$, take a root $\alpha$ of

$$
T^2+AT+A=0,\qquad u=1+\alpha,\qquad K=\mathbb Q(\alpha).
$$

Require only that $D(x)=x\ell_K(x)$ respect $1+\alpha=u$ and that $\ell_K(u)$ be integral at the split primes above 3 and 5 whenever these primes split. The extension may be chosen separately for every $A$. **Then $\ell_{\mathbb Q}=0$.**

Indeed $A(A-4)$ lies strictly between $(A-3)^2$ and $(A-2)^2$, so $K$ is real quadratic. The norm of $u$ is 1. Since $\alpha^2=-Au$ and $D(1)=0$, multiplicativity of the logarithmic derivative and the single additive identity give

$$
2\ell_K(\alpha)=\ell_{\mathbb Q}(A)+\ell_K(u),\qquad
u\ell_K(u)=\alpha\ell_K(\alpha).
$$

Elimination yields the necessary equality

$$
\ell_K(u)=-\frac{A\ell_{\mathbb Q}(A)}{2\alpha+A},
\qquad (2\alpha+A)^2=A(A-4).
$$

For $q\in\{3,5\}$ and $m\ge1$ choose $A$ satisfying

$$
A\equiv 4+q^{2m}\quad (\mathrm{mod}\ q^{2m+1}).
$$

The discriminant divided by $q^{2m}$ is a unit congruent to 4 modulo $q$, hence a square in $\mathbb Q_q$ by Hensel. The prime splits and the field different is trivial there. The denominator has valuation $m$ at either place, forcing $v_q(\ell_{\mathbb Q}(A))\ge m$.

Now 2 generates the units modulo all powers of 3 and 5. Its orders modulo those primes are 2 and 4 respectively, and $v_q(2^{q-1}-1)=1$ in each case. The binomial expansion shows that raising a principal unit to the $q$-th power increases the valuation of its difference from 1 by exactly one, proving the order claim.

First take $q=3$ and $A=2^j$ satisfying the congruence. Modulo 9 this forces $j\equiv2$ modulo 6, so $v_3(j)=0$. Consequently $v_3(\ell_{\mathbb Q}(2))\ge m$ for every $m$, giving $\ell_{\mathbb Q}(2)=0$. For any odd prime $p$, use $q=3$ unless $p=3$, when we use $q=5$. Take $A=p2^j$ satisfying the same congruence. Then $\ell_{\mathbb Q}(A)=\ell_{\mathbb Q}(p)$ and again $m$ is arbitrary. This kills every prime, and the sign is torsion.

For a concrete first failure, $A=256$ has $A-4=9\cdot28$. It forces $3\mid8\ell_{\mathbb Q}(2)$ locally, excluding the weight $\ell_{\mathbb Q}(2)=1/2$. The [checker](../scripts/verify_abc_candidates.py) also constructs the exponents by successive lifting through twelve values of $m$ using modular arithmetic alone.

The obstruction is to retaining **one rational restriction** while enforcing all these extension identities. It allows arbitrary behavior on other sums. A choice that varies on the rational inputs with the extension triple, or a controlled defect in that identity, requires a different test.

## Reproducible screen

Run `node scripts/abc_candidates.js 1000` for the [exact results](abc-candidates.json). The scan uses positive primitive triples up to interchanging $a,b$ and the ten examples in [David Roe's table](https://math.mit.edu/~roed/writings/talks/2012_11_16.pdf). All comparisons use integer tenth powers. A deliberately strict diagnostic asks whether the displayed bound on $c/R$ is at most $c^{1/10}$ with constant one. Failure at a finite example does not disprove an asymptotic estimate with an unspecified constant.

| Bound tested | At or below target among 152,095 triples with $3\le c\le1000$ | At or below target among ten examples |
| --- | ---: | ---: |
| First q variation | 0 | 0 |
| Best scalar Frobenius projection | 0 | 0 |
| Weighted sup over all primes | 0 | 0 |
| Projected lattice $2M_\ast$ | 151,884 | 0 |
| Smallest nonzero determinant $s/(ab)$ | 152,026 | 0 |
| Unavoidable lower bound $c/R$ | 152,083 | 0 |

The raw scan also includes $(1,1,2)$. Only the q and Frobenius scores meet the numerical target there, and both fail the Wronskian identity. The lattice has no nonzero witness there. All ten large examples fail even the unavoidable lower bound test. For them the informative number is the overhead over $c/R$. The ten values of $s/(abc/R)$ in table order are $1,1,2,2,1,1,3,1,2,6$.

**Why the minimum is exact.** For $A,B>0$ the scanner solves the single congruence $Ai+Bj=0$ modulo $C$ by Bézout, then Gauss-reduces a basis $u,v$ in the scaled coordinates. Write $\|u\|_2\le\|v\|_2$ and $|u\cdot v|\le\|u\|_2^2/2$. If $u$ is off the diagonal, a minimizer $iu+jv$ has Euclidean norm at most $\sqrt2\|u\|_2$. Projection perpendicular to $u$ gives $|j|\le1$, then projection along it gives $|i|\le1$. If $u$ is diagonal, $|j|\ge2$ already costs more than $v$ in sup norm. At $|j|=1$ the reduced $v$ minimizes the absolute midpoint, hence the sup norm. So the four directions $u,v,u+v,u-v$ suffice. After choosing the positive sign of $x-y$, lexicographic order breaks ties for the ordered inputs. This chooses a canonical projected vector in these coordinates.

The scanner checks the whole candidate ball directly through $c=36$. The [independent Python check](../scripts/verify_abc_candidates.py) certifies all ten large minima by solving congruences for each possible smaller determinant, without using Gauss reduction.

## Current decision

| Candidate | Wronskian | Poles | Height | Extensions | Frobenius |
| --- | --- | --- | --- | --- | --- |
| First q variation | Fail | Pass | Fail | Open | Open |
| Single lift and weighted vector | Fail | Pass | Fail | Open | Open beyond the base ring |
| Projected additive lattice, $c\ge3$ | Pass | Pass | Open | Fail for a fixed scalar restriction with the quadratic identities | Open |

The next test is to permit an additive defect $E=D(u)-D(\alpha)$ on the quadratic triples. Elimination gives $(2\alpha+A)\ell_K(u)=-A\ell_{\mathbb Q}(A)+2\alpha E/u$ since $2\alpha+A=\alpha(2+\alpha)/u$. Any proposed defect must supply the required cancellation at split primes and fit the height budget on all conjugates. The projected lattice also needs an independent estimate on the nonzero determinant.

## Single-point Roth test

[One approximation and its derivative](RothContact.pdf) gives a function-field proof and tests [the tower lattice](https://github.com/agalatan/arithmetic-jets/issues/312), Buium's operator and Pasten weights on the same cubic residual. A small input tangent is easy to construct by Bézout. The difficult estimate is the relative variation of the residual. The first tower lattice adds a precise radical cost to this estimate.

Run `node scripts/roth_contact.js` with GNU `factor` (on macOS, set `FACTOR=gfactor`) to reproduce the [34 rows](roth-contact.json) and verify the polynomial controls through degree 20. The [source](RothContact.tex) separates the paper proofs from the finite tests.
