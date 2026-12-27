# The exact ordinary elliptic Tate witness spectrum and an isogeny-blindness theorem

This develops the selected Continent A quantitative calibration. All objects are unconditional. It is not a general Hodge–Tate theorem, nor a claim that the classical CM theory below is new.

## 1. Exact discriminant law

Let E/F_p be ordinary, p>3 prime, A=E² with product principal polarization H=F_1+F_2. Write O=End(E over the algebraic closure), an order in an imaginary quadratic field K, and Δ<0 its discriminant. Let D(E) be the least effective divisor H-degree cutoff whose classes span the rational geometric Tate divisor space (span may be taken over Q_l for l≠p). Set

    d(Δ) = (|Δ|+epsilon)/4,
    epsilon=0 if Δ=0 mod 4, epsilon=1 if Δ=1 mod 4.

**Theorem.** D(E)=ceil(2 sqrt(d(Δ))). In particular the entire first completion threshold on ordinary elliptic squares is an exact integral-order invariant, not an isogeny invariant.

Proof. The order O has a Z-basis 1, (b+sqrt(Δ))/2 with b in {0,1} giving the parity of Δ. For u,v integers, the degree (positive norm) of a noninteger endomorphism is

    deg(u+v(b+sqrt(Δ))/2)=(u+vb/2)²+v²|Δ|/4, v≠0.

For |v|=1 the minimum over u is d(Δ); larger |v| cannot reduce it, since |Δ|>=3. Thus there is an actual endomorphism α outside Q of degree d=d(Δ), and every non-scalar integral endomorphism has degree at least d. The Frobenius π over F_p has degree p and is not a scalar, since p is not a square, so d<=p.

Under the product polarization NS(A)_Q is Q² plus End^0(E) as Rosati-symmetric two-square matrices. For an irreducible curve with projection degrees a,b, the induced correspondence on E is α_C=g_* f^* based on the normalization, with deg α_C<=ab<=((a+b)/2)² (the exact Rosati argument in mixed-cycle-calibration.md). A component with constant projection has scalar zero correspondence. Every effective divisor of H-degree less than 2√d therefore has its off-diagonal entry in Q. Its class lies in a three-dimensional subspace, even allowing arbitrary rational combinations. This is a strict subspace of the dimension-four rational geometric Tate space. Indeed the ordinary Frobenius eigenvalues on H¹ have distinct p-adic slopes 0 and 1, so their ratio is not a root of unity; on H²(A)(1) precisely four eigen-directions are fixed by a suitable power. Their algebraicity here follows directly from the two fiber and two independent graph classes, without invoking the general Tate conjecture.

Put S=ceil(2√d), m=floor(S/2), n=ceil(S/2), so mn>=d. If mn>d, the integral Hermitian matrix with diagonal m,n and off-diagonal α defines an ample line bundle, whose positive Euler characteristic and ample vanishing give an effective divisor of degree m+n=S. Its off-diagonal part supplies the fourth dimension, while fibers and the identity graph supply the first three in degrees at most two.

If mn=d, then d<p except possibly d=p. But d=p is impossible in this balanced equality case for p>3: S>=5 implies both m,n>=2, so mn cannot be prime. Hence α is separable. Quotient E by a subgroup of its kernel of order m, giving q:E→E' degree m and α=gq with deg g=n. For f=q^vee, the irreducible image of (f,g):E'→A has degree at most S. If h is the degree of the map onto its normalization, then α=h α_C by the projection formula. Non-scalarity of α_C and its minimum degree d force h=1 exactly. Thus the endpoint gives an irreducible optimum. The same argument permits d=1, when m=n=1 and α is an automorphism. This proves the formula. ∎

## 2. Concrete polarized rational-realization obstruction

Over F_5 let

    E_1: y²=x³-x,          E_2: y²=x³-6x²+x.

Both are smooth and #E_i(F_5)=8, so trace a_5=-2 and common Frobenius polynomial x²+2x+5. They are explicitly 2-isogenous: translating x=X+1 in E_1 gives y²=X³+3X²+2X. The standard quotient by the rational point (0,0) on y²=X³+aX²+bX has target y²=W³-2aW²+(a²-4b)W with map away from the kernel

    W=X+a+b/X,    Z=y(1-b/X²).

Direct expansion gives Z²=W[(W-a)²-4b], the target equation. This rational map extends to the genus-one curves, sends O to O, and has degree two (the x-coordinate quadratic relation and y recover generically, kernel {O,(0,0)}). It is therefore an isogeny f:E_1→E_2. The j formula 256(a²-3b)³/[b²(a²-4b)] shows j(E_1)=3=1728 mod 5 and j(E_2)=1, neither supersingular j=0 nor the j=1728 point. Ordinarity also follows from a_5=-2 not divisible by 5.

The Frobenius field is Q(i), because π+1 satisfies (π+1)²=-4. The possible geometric endomorphism orders lie between Z[2i] and Z[i], index two. E_1 has the order-four automorphism and hence the maximal order; E_2 lacks such an automorphism (j≠1728 in characteristic >3), hence has exactly Z[2i]. Their discriminants are -4 and -16. By the theorem,

    D(E_1)=2,    D(E_2)=4.

The two squares are isogenous, so all rational l-adic and rational crystalline Frobenius realizations with tensor operations on cohomology are isomorphic. More strongly the comparison can be made rationally polarization-preserving. Over F_5 the automorphism i of E_1 is defined; 1+i has degree two. The rational isogeny

    u=f (1+i)^(-1) in Hom^0(E_1,E_2)

has u^dagger u=1, since f^dagger f=[2] and (1+i)^dagger(1+i)=[2]. Taking the product u²:E_1²→E_2² (notation denotes the product, not composition) yields an isomorphism of their polarized rational realizations, respecting Frobenius, cup products and divisor twists. It and its inverse are defined with denominators only at 2; thus they also induce isomorphisms on the 5-adic crystalline and prime-to-2,5 integral l-adic realizations. We do not claim integral comparison at l=2.

Nevertheless the normalized effective-cycle **degree filtration** differs: rank already four at cutoff two on E_1², but only three at cutoff two and three on E_2², becoming four at cutoff four. The discrepancy is independent of choice of comparison isomorphism because the ranks differ. Therefore neither the full rational polarized tensor realization with Frobenius, nor its collection of all rational realizations and slopes, reconstructs the degree-filtered effective Tate witness spectrum. Localizing away from the place carrying the integral order defect loses it even if one keeps all other integral realizations. This is a genuine cross-world nonreconstruction theorem, rather than a counterexample to rational Tate (which holds on both squares).

## 3. A quantitative ordinary non-CM arithmetic consequence

Let E/Q be a fixed non-CM elliptic curve with j=j(E)∈Q, and let p run through good ordinary primes (exclude finitely many denominators and reductions with j=0 or 1728). With Δ_p the geometric endomorphism order discriminant and D_p=D(E_p), the core theorem above gives D_p→infinity, with the following effective weak lower estimate.

For a smallest noninteger endomorphism α of E_p, its degree d=d(Δ_p)≤p. If d=p there is already a much stronger square-root lower bound D_p>=2√p. Otherwise α is separable, and its geometric kernel has finite abelian type Z/h × Z/k, h|k, of order d. It contains E_p[h] (the h-torsion group has exactly h² points), so α=[h] β with β a cyclic endomorphism of degree n=d/h² (factor through [h] and commute scalar multiplication). In this *minimal* situation h=1 because β is non-scalar and otherwise smaller degree. Also n=d>=2 as the reductions with exceptional automorphisms have been excluded.

For each n≥2 the classical integral modular polynomial Φ_n(X,Y) vanishes at the pair of j-invariants of a cyclic n-isogeny in characteristic p not dividing n. Thus p divides the numerator of the nonzero rational Φ_d(j,j); nonzero because a complex non-CM elliptic curve has no nontrivial cyclic self-isogeny. By the coefficient-height bounds of Breuer–Gijón Gómez–Pazuki, [*Explicit bounds on the coefficients of modular polynomials and the size of X_0(N)*](https://arxiv.org/abs/2310.14428), Theorem 1.1, the logarithmic coefficient height is O(ψ(d) log(2d)), ψ(d)=d prod_(l|d)(1+1/l). If j=A/B in lowest terms, the integer B^(2ψ(d)) Φ_d(A/B,A/B) is divisible by p and nonzero. Its logarithmic absolute value is at most h(Φ_d)+2ψ(d)log max(1,|A|,|B|)+2log(ψ(d)+1). Expanding the product in ψ gives ψ(d)/d=sum_(e|rad(d)) 1/e<=H_d<=1+log d. This elementary estimate suffices:

    log p <= C_E d (log(2d))².

Since d>=2, inversion gives d>=c_E log p/(log log p)² for large p (use d<=log p, else immediate). Thus

    D_p >= c'_E sqrt(log p)/log log p.

The bound can be strengthened with classical sharper estimates on ψ, but this proof requires no prime distribution or unverified recent input. Its constants depend on the fixed j. There is no universal such bound over moving j: the explicit finite-field isogeny example and fixed CM model show why generic arithmetic marking matters. This is a positive quantitative cycle witness theorem about fixed non-CM reductions, not a prime-counting conjecture or a proof of the high-codimension Tate problem.

## 4. Why this is not a flagship wrapper

The exact discriminant law and polarized isogeny counterexample show that the effective-cycle degree filtration is a meaningful mixed integral/geometric object invisible to rational Frobenius invariants. But the law here follows from the rank-one elliptic endomorphism structure and Rosati positivity. It cannot simply be asserted for arbitrary Weil or higher-codimension cycles (which need not be graph correspondences). A speculative universal degree estimate for all Tate classes would be an effective version of Tate itself; without an independent characteristic-zero mechanism, there is no second major conditional pillar. The four-gate screening therefore preserves the result, not an inflated architectural nomination.

## 5. The same nonreconstruction simultaneously in characteristic zero and split characteristic

The isogeny of Section 2 is defined over Q before reduction. In characteristic zero j(E_1)=1728, j(E_2)=287496, so the two elliptic curves are CM-isogenous with rational endomorphism field Q(i). In the rational identification via f, the endomorphism f i f^dual on E_2 corresponds to 2i and is integral; i is not integral, since j(E_2)≠1728. Thus the two geometric orders are Z[i] and Z[2i] already in characteristic zero. The same Rosati/minimal norm proof of Section 1 applies with rational Hodge classes in place of Tate (Lefschetz (1,1)), because all isogenies are separable and the algebraic divisor dimension is four. Their optimal characteristic-zero Hodge divisor degree budgets are therefore 2 and 4 respectively.

The rational isogeny u=f(1+i)^(-1) is defined over Q(i) and polarization-preserving rationally; u×u gives the same rational polarized Hodge cohomology and compatible rational l-adic Galois realizations, including all tensor operations and cup products. Smooth specialization at good primes gives the matching rational crystalline/Frobenius realizations. At every sufficiently large split prime p≡1 mod4 the transported orders still contain i in the first case and 2i in the second, and the j-invariants stay unequal to each other (and to 0 for E_2) outside finitely many primes. Ordinarity of both follows from the isogeny and the Hasse invariant of E_1. Hence the optimal budgets remain respectively 2 and 4 at every such split prime.

This supplies a mixed-characteristic nonreconstruction on **one pair of fixed arithmetic varieties**, not just isolated finite-field examples: identical rational polarized Hodge/étale/crystalline tensor realizations connected by a rational isogeny, but distinct effective-degree filtrations in characteristic zero and infinitely many good reductions. The defect is integral/geometric. It does not violate any rational Hodge or Tate conjecture, and does not assert blindness of a comparison theory that retains the relevant integral lattice, polarization and effective cycle data.
