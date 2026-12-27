# Exact characteristic-dependent cycle-degree calibration on a CM elliptic square

**Status:** unconditional theorem in codimension one; not a new Hodge–Tate flagship. The thresholds are for effective divisor generators with arbitrary rational linear combinations allowed. No assertion about higher codimension is implicit.

## 1. Statement

Let (E:y^2=x^3-x), and write (A=E^2), with product principal polarization (H=F_1+F_2), where (F_j) are the two fiber divisors. For a geometric fiber in characteristic (p>3), define (D_p) to be the least integer (D) such that the classes of effective divisors (C) satisfying $H\cdot C\le D$ span the rational geometric Tate divisor space (equivalently, span it after extension to any $\mathbb Q_\ell$, $\ell\ne p$). In characteristic zero replace Tate divisor space by rational Hodge divisor space, and call the threshold (D_0).

**Theorem.**
```text
D_0 = 2,
D_p = 2                         if p ≡ 1 (mod 4),
D_p = ceil(sqrt(p+1))            if p ≡ 3 (mod 4).
```

In particular the fixed arithmetic model has an unbounded characteristic-dependent cost to span Tate classes, despite every fiber having its divisor Tate conjecture known in this example. The exact normalized asymptotic along inert primes is $D_p/\sqrt p\to1$.

## 2. Correspondence dictionary and degree bound

For an elliptic curve over an algebraically closed field, the product principal polarization identifies $\mathrm{NS}(E^2)_\mathbb Q$ with Rosati-symmetric matrices
```text
[ m    α  ]
[ α†   n  ]
```
where m,n are rational and α belongs to the rational endomorphism algebra of E. The integral version has integral diagonal entries and α in End(E). Under this identification the H-degree is m+n. One can equivalently use the two fiber intersections and the normalized correspondence homomorphism, which may transpose the off-diagonal entries under the choice of ordering. The graph of an endomorphism has that endomorphism or its adjoint as its correspondence entry, and graph degree $1+\deg\alpha$. For this dictionary see Mumford, *Abelian Varieties*, the theorem of the square and the polarization homomorphism; Milne, *Abelian Varieties*, the dual abelian variety and Rosati involution.

Let C be an irreducible curve with both projections nonconstant, and let f,g from its normalization to E have degrees a,b. The induced endomorphism is $\alpha_C=g_*f^*$, using the canonical principal polarizations of the Jacobians. It satisfies
```text
deg α_C ≤ ab ≤ (a+b)^2/4.
```
Indeed, the adjoint of pullback is the norm map and $g_*g^*=[b]$, $f_*f^*=[a]$. The element $P=g^*g_*/b$ is a self-adjoint idempotent on the rational endomorphism algebra of the Jacobian. Indeed $(1-P)^\dagger(1-P)=1-P$, so the sandwich by $f^*$ and its adjoint is a Rosati square. Hence
```text
α_C† α_C = b f_* P f^* ≤ b f_* f^* = [ab].
```
The inequality is in the positive Rosati order; the symmetric part of the endomorphism algebra of an elliptic curve consists of scalars, and $\alpha_C^\dagger\alpha_C=[\deg\alpha_C]$. This also applies to inseparable finite morphisms. If a projection is constant the correspondence entry is zero. For an effective (possibly reducible) divisor of degree at most D, every irreducible constituent has degree at most D since H is ample.

## 3. Inert-prime lower bound

Take (p>3), $p\equiv3\pmod4$. The automorphism i is given by $(x,y)\mapsto(-x,\sqrt{-1}y)$. Counting points by pairing x and -x gives $\#E(\mathbb F_p)=p+1$, because the quadratic character of -1 is -1. Thus the p-power Frobenius endomorphism π satisfies $\pi^2=[-p]$. Directly from the formulas,
```text
i² = -1,       π² = -p,       πi = -iπ.
```
The four elements $1,i,\pi,i\pi$ are rationally linearly independent: the first two commute with i, the latter two anticommute, and neither pair has a nonzero rational relation. They exhaust $\mathrm{End}^0(E)$, the quaternion algebra of dimension four (also follows from the classical dimension bound on elliptic-curve endomorphism algebras). The centralizer of i is precisely $\mathbb Q(i)$.

For any integral endomorphism α outside this centralizer, $u=\alpha i-i\alpha$ is nonzero. Its differential vanishes because endomorphisms act on the one-dimensional tangent space through scalars. A nonzero endomorphism of an elliptic curve is finite, and zero differential implies inseparable degree at least p. The square root of the degree is the positive Rosati norm; its triangle inequality and $\deg i=1$ give
```text
p ≤ deg u ≤ 4 deg α .
```
Since degrees are integers, every such α has degree at least
```text
d = (p+1)/4.
```
A curve with H-degree less than $2\sqrt d$ therefore has correspondence entry in $\mathbb Q(i)$, by Section 2. The same holds for any effective divisor of that degree, by summing components. These classes lie in the dimension-four subspace $\mathbb Q^2\oplus\mathbb Q(i)$ of the dimension-six Néron–Severi space.

Over $\mathbb F_{p^2}$, Frobenius acts by the scalar -p on $H^1(E)$ (using geometric Frobenius conventions and the corresponding Tate twist). Hence it acts trivially on $H^2(A,\mathbb Q_\ell(1))$. All six dimensions are geometric Tate classes. They are algebraic here: the two fibers and graphs of $1,i,\pi,i\pi$ give six independent Néron–Severi classes, and the divisor class map is injective on the rational Néron–Severi group by the Kummer sequence. We conclude
```text
D_p ≥ ceil(2 sqrt(d)) = ceil(sqrt(p+1)).
```

## 4. Inert-prime constructive upper bound, including the square endpoint

All E[2] points are rational over the prime field: their x-coordinates are 0,1,-1. Consequently $1+\pi$ annihilates E[2], and because [2] is a separable quotient by E[2], it factors through [2]. The endomorphism
```text
α = (1+π)/2
```
is therefore integral. The Rosati adjoint of π is its dual $\pi^\dagger=-\pi$, and α has degree exactly d. This attains the lower bound on degree outside the centralizer. The same is true of $i\alpha$.

Put $S=\lceil2\sqrt d\rceil$, $m=\lfloor S/2\rfloor$, $n=\lceil S/2\rceil$. Since $d$ is integral and $S^2/4\ge d$, we have $mn=\lfloor S^2/4\rfloor\ge d$.

**Strict case (mn>d).** The integral Hermitian matrices with diagonals m,n and off-diagonal entries α and $i\alpha$, respectively, are positive definite by the Schur complement criterion. They define ample line bundles on A (the polarization/Rosati positivity criterion). Each has an effective divisor representative because ample line bundles on an abelian variety have vanishing higher cohomology and positive Euler characteristic, in arbitrary characteristic. Both have H-degree exactly S. Their off-diagonal entries, together with 1 and i, span the full quaternionic algebra: modulo $\mathbb Q(i)$, α and $i\alpha$ are the independent vectors π/2 and iπ/2.

**Endpoint (mn=d).** Here one cannot merely assert strict ampleness. Instead, factor α through a separable isogeny of degree m. Indeed (d<p), so its kernel is finite étale of order d; its finite abelian group of geometric points has a subgroup of every divisor order, in particular m. Quotienting by such a subgroup gives $q:E\to E'$, $\deg q=m$, and $g:E'\to E$ with $gq=\alpha$, $\deg g=n$. Let $f=q^\vee:E'\to E$ denote the dual isogeny. The image of $(f,g):E'\to E^2$ is an irreducible curve C. Since both isogenies are separable, the map to its normalization is finite of some degree h; the projection degrees of C are m/h and n/h. Thus its H-degree is $(m+n)/h\le S$. The push-pull correspondence of the parametrized image is
```text
g_* f^* = g q = α = h α_C .
```
This uses the projection formula on the normalization, and is valid whether or not h=1. In fact h=1: if h>1, the noncentral endomorphism α_C would have degree d/h²<d, contradicting Section 3. Thus the endpoint gives an irreducible curve of degree exactly S. Repeat with $i\alpha$.

Together with the two fibers (degree one) and the graphs of 1 and i (degree two), these two effective curve classes span the entire rational geometric Tate divisor space. Thus $D_p\le S$, proving equality in both cases.

## 5. Two other exact calibrations

**Characteristic zero.** For the CM elliptic curve E over C, $\mathrm{End}^0(E)=\mathbb Q(i)$, so $\mathrm{NS}(E^2)_\mathbb Q$ has dimension four. By Lefschetz (1,1) it is the entire rational Hodge divisor space. Fibers and graphs of 1 and i give degree at most two generators. Degree-one effective curves are fibers: a curve with two nonconstant projections must have H-degree at least two; an effective divisor of degree one has just one irreducible component. Hence (D_0=2).

**Split primes.** If $p\equiv1\pmod4$, the elliptic curve is ordinary. For example its Hasse invariant, the coefficient of $x^{p-1}$ in $(x^3-x)^{(p-1)/2}$, is a nonzero signed binomial coefficient with indices $(p-1)/2$ and $(p-1)/4$. Thus its geometric endomorphism algebra is the imaginary quadratic field $\mathbb Q(i)$ (it contains i and is ordinary). The geometric Tate divisor space has dimension four: over a finite extension, the normalized eigenvalues of Frobenius on the cross term are 1,1, and the two reciprocal ratios of the eigenvalues on H¹(E). The latter ratios are not roots of unity by ordinarity (their p-adic valuations are nonzero). Together with the two scalar fiber directions this gives four. The same fibers and graphs span, and the degree-one obstruction remains. Hence (D_p=2).

## 6. Consequences and limits

* **No uniform bounded-degree realization:** a family over a fixed arithmetic base, of fixed dimension and polarization, can have a sharp $\sqrt p$ divergence of the degree required to span rational Tate classes. The obstruction holds even allowing unlimited rational combinations of low-degree effective cycles; merely multiplying coefficients cannot cure it.
* **No single-lift completion:** over an inert prime all six divisor classes are Tate. Every characteristic-zero abelian surface has $h^{1,1}=4$. Specialization of a single characteristic-zero abelian surface, even after isogeny, cannot cover all six dimensions.
* **A positive finite-field realization mechanism:** the commutator detects the arithmetic-specific directions quantitatively; the positive Hermitian cone or isogeny factorization supplies exactly the corresponding optimal effective-degree certificates. Thus allowing characteristic-dependent thresholds genuinely changes what can be represented.
* This does **not** solve any open high-codimension Hodge or Tate conjecture. The mixed characteristic-zero and positive-characteristic bridge here is a sharp calibration and obstruction, not a purported general flagship or independent second open pillar.

## 7. Literature and scope firewall

Classical background: Mumford, *Abelian Varieties* (polarization homomorphisms and Rosati positivity); Milne, [Abelian Varieties](https://www.jmilne.org/math/CourseNotes/AV.pdf) (duality, isogenies and endomorphisms); Silverman, *The Arithmetic of Elliptic Curves* (reduction, Frobenius and ordinary/supersingular dichotomy). The exact threshold above is derived directly from those standard facts and should be treated as a proved calibration, not a claim of priority without further literature review.

Recent primary work relevant to why this is not promoted into a two-pillar flagship:

1. T. Agugliaro, [Examples for the standard conjecture of Hodge type](https://ems.press/journals/dm/articles/14299434), *Documenta Mathematica* 31 (2026), 855–904, Theorem 1.1: exceptional Tate classes in higher-dimensional abelian varieties may not arise from CM liftings, so positive-characteristic algebraicity cannot be reduced to simultaneous CM lifting by fiat.
2. OpenAI, [The rational Hodge conjecture for CM abelian varieties (September 30, 2026)](https://github.com/openai/math/blob/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-September-30-2026/build/sections/01-introduction.tex), announces the CM result and invokes Milne's reductions to finite-field abelian Tate. This is a manuscript announcement, not asserted here as independently certified resolution.
3. OpenAI, [Monodromy and algebraic relations among periods (December 11, 2026)](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026) and [The Mumford–Tate conjecture for abelian varieties](https://github.com/openai/math/tree/main/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026), are relevant announcements blocking an unqualified claim that these abelian pillars are independently untouched.
4. OpenAI, [The Tate conjecture for divisors in positive characteristic (December 19, 2026)](https://github.com/openai/math/tree/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026), announces a broader divisor theorem. The elementary computation here does not depend on that manuscript.

For explicit endpoint checks, p=7 has d=2, S=3, mn=2, so the isogeny factorization is indispensable; p=11 has d=3, S=4, mn=4, so the strictly ample construction works; p=5 has threshold 2 by the split-prime case.

The calibration therefore survives regardless of how the recent announcements are ultimately evaluated.
