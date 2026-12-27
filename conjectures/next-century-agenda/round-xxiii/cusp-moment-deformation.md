# Cuspidal moment-deformation tube (RMDT): a provisional research target

**Origin:** round-XXIII formulation, related to UFZT's analytic bridge but on a different family of exponential sums. **Status:** open reserve, not a seventh independent flagship or an SSS+ claim. We prove a conditional Ramanujan implication, an exact obstruction model, and spell out what must still be audited: whether general complex multiplicative mean-value theory already gives a converse under temperedness. The target concerns finite unramified places of cuspidal GL_r over Q, not all groups or archimedean temperedness.

## 1. Canonical family and easy pressure

Let π be a fixed unitary cuspidal automorphic representation of GL_r(A_Q), with normalized unramified Satake parameters α_{p,j}. Let λ(p^m)=h_m(α_{p,1},…,α_{p,r}) be the standard L-coefficient. At ramified primes put all weights equal to 1. For unramified primes put

    a(p^m) = max(1, |λ(p^m)|²), a(1)=1,
    a(n)=∏_{p^m||n} a(p^m),
    Z_X(w) = X^{-1} Σ_{1≤n≤X} exp(w log a(n)), X integer.

The order and eigenvectors are irrelevant; the cutoff and prime-power normalization are explicit. Z_X is an entire exponential sum, Z_X(0)=1. **Tube target:** for every R>1, there exists δ=δ(π,R)>0 such that Z_X is nonzero on dist(w,[0,R])<δ for all sufficiently large X. Uniformity in π is NOT claimed. This is a zero-free condition on an integer-weighted family of coefficients, not on L(s,π) itself.

The only arithmetic input needed for the easy pressure is the classical absolutely convergent Rankin–Selberg Euler product for π×π̃ at real s>1. The Schur Cauchy identity shows the coefficient of p^{-ms} in its unramified factor is Σ_{|ν|=m}|s_ν(α_p)|² ≥ |h_m(α_p)|². All these coefficients are nonnegative. After dropping finitely many ramified factors, this implies convergence of Σ_{(n,S)=1}|λ(n)|²/n^s for s>1. Consequently a is bounded coefficientwise by the convolution of 1 with these squared unramified coefficients (at a bad prime the right side is 1). Its Dirichlet series converges for s>1. For any ε>0, Σ_{n≤X}a(n)≤C_ε X^{1+ε}. Since a≥1, for 0≤t≤1,

    0≤ log Z_X(t)/log X ≤ ε+log C_ε/log X → 0.

No Ramanujan conjecture, high symmetric powers or recent preprint is used. Cuspidality enters precisely here through Rankin–Selberg absolute convergence on the right of 1; arbitrary shifted Euler products from round XXI cannot simply be substituted. The argument needs this easy pressure, not a formal label of cuspidality alone.

## 2. Full conditional reduction to finite-place Ramanujan

Fix R and assume the tube target on the convex domain Ω=dist(w,[0,R])<δ. Since Ω is simply connected, choose the holomorphic logarithm with log Z_X(0)=0. Write H_X=log Z_X/log X. For a compact K⊂Ω, let B=max(1,sup_{w∈K} Re w). From a(n)≤C_ε n^{1+ε}, |Z_X(w)|≤max(1,C_ε^B X^{B(1+ε)}), so Re H_X locally bounded above. Borel–Carathéodory on disks, starting at 0 and propagating over finite overlapping disk chains in Ω, bounds |H_X| on each compact. Indeed on a disk of radius 2r a bound on Re H and a bound on the center value bound H on radius r; these bounds propagate from a known center to a nearby center. Montel gives subsequential compact convergence. Every limit vanishes on [0,1], because Z_X is positive there and the normalized branch agrees with the real logarithm. By the identity theorem every limit vanishes on Ω. Hence for each fixed R, Z_X(R)=X^{o(1)}.

For a fixed good prime p, the generating function Σ_{m≥0} λ(p^m) T^m=∏_j(1−α_{p,j} T)^{-1} has radius exactly 1/M_p, M_p=max_j|α_{p,j}|: the numerator is 1, so no maximal pole cancels even with repeated parameters. Cauchy–Hadamard gives limsup_m |λ(p^m)|^{1/m}=M_p. Choosing X=p^m along a realizing subsequence, positivity yields

    Z_X(R) ≥ p^{-m} max(1, |λ(p^m)|²)^R,
    2R log_p M_p ≤ 1.

Taking R→∞ gives M_p≤1. Unitarity of the central character gives ∏_j|α_{p,j}|=1, hence all moduli equal 1. This is the generalized Ramanujan conjecture at every unramified finite place for these representations. In fact if M_p>1, every fixed R>1/(2 log_p M_p) forces zeros at distance tending to zero from [0,R] along a prime-power subsequence, by the contrapositive of the compactness argument. We do not claim to locate them for actual cusp forms.

## 3. Exact critical-layer countermodel: one non-tempered prime

To understand why the deformation is substantive, fix p and 0<b<1. Define multiplicative artificial weights a(n)=p^{b v_p(n)}. Its Dirichlet series converges at s>1 and the easy pressure on [0,1] is zero (the geometric sum is bounded there). For X=p^M and q=p^{bw−1}, counting valuations gives exactly

    Z_{p^M}(w)=(1−1/p) Σ_{k=0}^{M−1}q^k+q^M.

At the critical r*=1/b, set w=r*+u/(b M log p); q=e^{u/M}. Then M^{-1} Z tends locally uniformly in u to (1−1/p)(e^u−1)/u, with removable value 1−1/p at u=0. Its simple zeros 2πik, k≠0, imply by Rouché zeros

    w_{M,k}=r*+(2πik+o(1))/(b M log p).

Thus even a SINGLE bad local coefficient with completely benign low-moment pressure forces a microscopic coexisting-phase zero line at the high-moment threshold. This is an exact multiplicative countermodel, not an automorphic representation. The shifted entire L-products of round XXI need not have the required first-moment anchor; neither this model nor those products refute the cuspidal target.

## 4. Why real moments alone are not a new conjecture

Under finite-place temperedness |λ(p^m)|≤binom(m+r−1,r−1). The resulting bound a(n)≤d_r(n)²=n^{o(1)} (standard divisor bound, or bound finitely many small primes separately and use polynomial-in-m growth for the rest) implies every real fixed moment is X^{o(1)}. Combined with Section 2's single-coefficient argument, this real assertion is equivalent to Ramanujan. It is not a new flagship. Zero-free complex tubes could contain more information; we have **not** established strict logical separation in the actual automorphic class. In a general triangular array even uniformly subpower weights can have zeros approaching the axis: half weights 1 and half exp(√log X) yield Z=(1+exp(w√log X))/2, with zeros iπ(2k+1)/√log X. This is only an array, not multiplicative. One must check whether a complex mean-value theorem implies the tube assuming Ramanujan; if so the proposed target is a reformulation, not a new independent flagship.

## 5. Two actual cuspidal nontrivial calibrations

For a finite-order odd irreducible 2D dihedral Galois representation, automorphic induction of the inducing finite-order Hecke character of its imaginary quadratic field gives a classical cuspidal weight-one theta series. This is a classical input, not a proof of general functoriality. At every good prime it has the finite-image eigenvalues of Frobenius. Here are two different groups and distributions, neither scalar:

* S₃: the splitting field of x³−2 has group S₃ (irreducible by Eisenstein, nonsquare discriminant −108). The standard representation is induced from a nontrivial character of its cyclic index-two A₃ over Q(√−3). Complex conjugation is a transposition, hence determinant −1. The classes have sizes 1,3,2 and traces 2,0,−1. Its class-averaged local weight is κ_S(w)=(4^w+5)/6.
* D₄ (order 8): Q(2^{1/4},i) is the splitting field of x⁴−2, of degree eight because Q(2^{1/4}) is real quartic. Rotation of the four roots and conjugation give the dihedral group. The standard two-dimensional irreducible rotation/reflection representation is induced from a primitive character of C₄ over Q(i); complex conjugation is a reflection. Traces ±2 occur only on the identity and central half-turn; all other traces are zero. Thus κ_D(w)=(4^w+3)/4.

To prove the tube for these actual forms, expand the class function A_w(C)=max(1,|tr ρ(C)|²)^w into irreducible characters, with coefficient κ(w) for the trivial character. All nontrivial irreducibles in these particular groups are degree-one or induced from those cyclic subgroups; their Artin L-functions are classical Dirichlet or Hecke L-functions. Their holomorphy and nonvanishing at 1 are classical. The Dirichlet series F(s,w)=Σ a(n)^w n^{-s} therefore factors as ζ(s)^κ(w) times the product of these finitely many nontrivial L-functions raised to the appropriate character coefficients, times H(s,w). At good primes the linear p^{-s} terms agree, leaving a locally uniformly convergent remainder Euler product in Re s>1/2: |λ(p^m)|≤m+1 and bounded Re w gives polynomial growth in m. At the finitely many bad primes use the explicit omitted-coefficient convention. Near s=1 and a compact real w interval the finitely many small Euler factors are nonzero by continuity (they are positive for real s,w); the large factors converge normally. Standard zero-free regions for the fixed Hecke L-functions allow the local logarithmic powers. Classical uniform complex-parameter Selberg–Delange then gives

    Z_X(w)=(log X)^{κ(w)−1}(C(w)+O(1/log X)),
    C(w)=lim_{s→1+}(s−1)^κ(w) F(s,w)/Γ(κ(w)).

The asymptotic is locally uniform in w on a thin neighborhood of [0,R]; the leading factor is analytic and strictly positive for real w (positive Euler factors, κ≥1). Compactness gives a thinner fixed capsule where C has no zero, and the uniform relative error tends to zero there. This proves the desired zero-free property for both cuspidal examples, with distinct exact pressure profiles on the loglog scale, not just the vanishing log X scale. In particular κ_S'(0)=log4/6, κ_D'(0)=log4/4 and κ_S''(0)=(log4)²/6, κ_D''(0)=(log4)²/4.

Inputs for this calibration: classical Hecke theta-series construction (e.g. [Darmon, Harris, Rotger and Venkatesh](https://www.math.mcgill.ca/darmon/pub/Articles/Research/79.DHRV/michigan.pdf)); parameter-uniform Selberg–Delange as in [de la Bretèche–Tenenbaum](https://arxiv.org/abs/2010.12929). These are load-bearing classical inputs for the calibrations only, not the Section 2 complex implication. We make no claim about a new proof of the known Ramanujan theorem for these weight-one forms.

## 6. Literature, scope and the century test

- The ICM 2026 [Arthur–Ramanujan announcement](https://epubs.siam.org/doi/10.1137/25M1810763) concerns unramified forms over function fields and geometric Langlands. It is neither an input nor a proof of this number-field assertion.
- [Low moments of Hecke eigenvalue sums](https://arxiv.org/abs/2609.15937), September 2026, studies low moments and multiplicative chaos. Its object is not the positive prime-power envelope exponential sum here.
- [Tenenbaum, effective complex multiplicative means](https://arxiv.org/abs/1709.01315) (revised July 2025) and [On effective mean-values of arithmetic functions](https://arxiv.org/abs/2507.10483) address comparison of complex functions against positive majorants. A fixed w-tube needs a *relative* asymptotic despite cancellation; an additive error relative to the real majorant may dominate the complex main term. We have not established that their most general hypotheses give or fail to give an RP⇒tube converse. This is the immediate literature/proof obstacle, not an assertion of priority.

There are genuine prospective follow-on questions if the tube is a new theorem: (1) reconstruct real moment thresholds from limiting zero currents and distinguish sparse exceptional primes from distributed deviations, (2) classify loglog pressure and its derivatives in cusp families, comparing finite-image and continuous Sato–Tate types, and (3) extend to multiple prime-power envelopes and joint Hecke parameters. But the current tube theorem alone would not establish these programs; they are research directions rather than logically forced new calculi. The family is analytically close to UFZT. Its exact conditional Ramanujan reduction and the finite-image models make it worth retaining as a **reserve**; the independent novelty and the strongest possible converse are unestablished, so it does not yet satisfy the fourth flagship pillar. No claim of an unconditional solution to Ramanujan, BSD, or Langlands.

## 7. Infinite-image calibration and the converse warning

For fixed non-CM holomorphic GL₂ cusp forms of trivial nebentypus, Deligne and the effective Sato–Tate theorem (see [Thorner](https://arxiv.org/abs/2002.10450)) provide a third, infinite-image setting. With normalized angles θ_p, set κ(w)=∫₀^π max(1,4cos²θ)^w (2/π)sin²θ dθ. The integrand has uniformly bounded variation on compact w sets. Effective Sato–Tate and partial summation therefore give Σ_{p≤x} a(p)^w log p=κ(w)x+O(x/(log x)^A) uniformly for some fixed A>0 (one can take A<1/2). The errors are summable after division by p log p. Temperedness gives the required summability of higher prime powers, since |λ(p^m)|≤m+1. In particular the complex prime average and the uniform positive majorant hypotheses of [de la Bretèche–Tenenbaum, Theorem 1.2](https://arxiv.org/pdf/2010.12929) hold on a sufficiently small disk about each real w₀; choose the majorant exponent r=max κ(Re w) on that disk with r−min Re κ(w)<A/2. The J=0 case gives a relative o(1) error in the leading Selberg–Delange formula from Section 5, uniformly on a smaller disk. The limiting Euler product divided by Γ(κ(w)) is analytic, positive on the real interval and nonzero in a sufficiently small neighborhood (prime discrepancy summable, higher-power tails absolutely summable). A finite subcover proves the fixed-tube statement for each compact interval. This uses established quantitative Sato–Tate, not merely qualitative equidistribution.

More generally the same reasoning works given temperedness and a sufficiently effective prime law for the bounded-variation local weights. This makes RMDT a possible corollary of stronger standard functoriality/Sato–Tate input, and lowers its independent flagship prospects. The 2025 complex mean-value comparison theorem cited above has discrepancy conditions (e.g. its (1.3), (1.4)) that do not immediately cover fixed imaginary w: the real-majorant discrepancy at primes generically grows like (Im w)² loglog X, rather than remaining small on the requisite large-prime ranges. We have NOT shown that another theorem cannot prove RMDT from temperedness alone. This is the highest-priority red-team check before promotion.
