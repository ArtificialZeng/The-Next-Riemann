# Period-marked adelic dynamics: cyclic ambiguity, transfer and exact energy calibrations

## 1. Full all-place and all-iterate blindness beyond exceptional maps

Let d≥3, m=d−1, f_a(z)=z^d+az and g_{a,ζ}=ζ f_a(z), with ζ an mth root of unity. These are maps on the *same marked projective line*. Multiplication R_ζ commutes with f_a, so
[
g_{a,ζ}^n(z)=ζ^n f_a^n(z).
]
Consequently their escape approximants d^{-n}log⁺|z_n| agree exactly at every place of any common number field, for every n. The Green functions, equilibrium measures (including Berkovich), canonical heights, preperiodic sets, and Arakelov–Zhang pair distances agree; common iterates occur at n=m. Their critical points coincide since g'=ζf'; along every locally marked critical section the escape potentials coincide identically, hence so do all their parameter dd^c currents and wedge powers where defined. This is a family identity, not only an equality of two heights.

Yet for generic a the fixed points of g are ∞, 0 and the m roots of z^m=ζ^{-1}−a. Their multiplier multiset is
[
\{0,ζa,\underbrace{d−mζa,\ldots,d−mζa}_{m}\}.
]
The sum is dm+(1−m²)ζa, distinguishing all m maps at any nonzero a avoiding the finite fixed-point collision set. The trace also varies with a, proving non-isotriviality of each family. In particular these data cannot recover even the period-one multiplier polynomial in a non-isotrivial family; generic maps are nonexceptional (the polynomial exceptional power/Chebyshev classes have only finitely many conjugacy types at fixed degree and Lattès maps have no exceptional point).

For odd d and integer b≥2 choose a=1−b^m, ζ=−1. The positive-leading f has four rational fixed points, 0,∞,±b. The negative-leading g has just 0,∞: its other fixed points satisfy z^m=b^m−2, which lies strictly between (b−1)^m and b^m, hence has no rational solution (rational roots of a monic integer polynomial are integral). The points ±b are instead exchanged by g. For d=3,b=2, f=z³−3z and g=−z³+3z (the Chebyshev endpoint). At every odd prime p the maps have good reduction and identical local Gauss equilibrium measure; their fixed points in P¹(F_p) are exactly 4 versus 3+(2/p). Indeed f's finite fixed divisor is z(z²−4), g's is z(z²−2). For p≡3,5 mod 8 the counts differ by two, whereas their full local escape potentials agree. This is an actual difference of period-marked Frobenius counts, not an inference from incoherent synthetic marginals. A nonexceptional version takes b=3, a=−8: for odd primes p not dividing 21 the counts are 4 versus 3+(7/p). The finite critical points of both maps escape at infinity (their absolute values start at sqrt(8/3), then multiply by 16/3, then escape), excluding power/Chebyshev types, and ∞ is exceptional, excluding Lattès. For example p=5 gives 4 versus 2.

For a=3/2 in the cubic family the critical points satisfy t²=−1/2, and f(t)=t while g(t)=−t. At a=−3/2 they satisfy t²=1/2 and f(t)=−t, g(t)=t. Thus even the whole family of marked critical escape currents does not distinguish fixed critical points from exchanged critical points.

**Boundary.** Equality of scalar equilibrium data cannot imply equality of graph correspondences, period spectra, splitting or rational fixed-point counts. Restoring the endomorphism itself as a marked graph immediately avoids this specific obstruction. This elementary cyclic-twist observation is not a proof of nonimplication between fully quantified conjectures concerning those graphs; it also does not prove the exceptional-family classifications afresh.

## 2. Positive marked transport model on powers and Chebyshev maps

For D=εd with ε∈{−1,1}, f(z)=ζ z^D, ζ a root of unity, the canonical height is h(z) (the absolute logarithmic Weil height); h(f(z))=d h(z). For nonzero points the local equilibrium on the unit circle is Haar and at nonarchimedean places the unit Gauss mass, since the map has good reduction. Put S_n=1+D+...+D^{n−1}. Then f^n(z)=ζ^{S_n}z^{D^n}, and Fourier orthogonality gives the exact mixed current
[
\int_{|z|=1}z^k\overline{f^n(z)^l}\,dμ
=ζ^{-l S_n}\mathbf 1_{k=lD^n}.
]
For k,l integers the proof is direct integration of the character z^{k−lD^n}; even when D is negative this formula remains valid. If ζ∈μ_q has exponent j relative to a fixed primitive qth root, the qth-root finite orbit model has fixed points solving (D−1)x≡−j (mod q); count gcd(q,D−1) when it divides j, zero otherwise. At any iterate replace D−1,j by D^n−1,jS_n. This yields exact marked finite/continuous transport, a positive model and a strong boundary to unmarked heights. No asymptotic independence on arbitrary marked tests follows: the surviving correlation equals a unit phase on the resonance k=lD^n.

Use the normalized Chebyshev polynomial C_d determined by C_d(z+z^{-1})=z^d+z^{-d}. It exists by C_0=2, C_1=x, C_{j+1}=xC_j−C_{j−1}. Push Haar under x=2cosθ to the arcsine measure with density 1/(π√(4−x²)) on (−2,2); the orthonormal nonconstant basis e_k(x)=√2 cos(kθ), k≥1, gives
[
\langle e_k,e_l\circ C_d^n\rangle=\mathbf1_{k=ld^n}.
]
For odd d, −C_d commutes with reflection and the sign factor is (−1)^{ln}. This follows as above by Fourier integration and the exact iterate. In the arithmetic sector preperiodicity for the quotient is equivalent to the lift being a root of unity (or 0/∞ mapping to ∞), since the quotient identifies z with z^{-1} and repetition yields z^{d^n±d^j}=1. These exceptional calibrations explain why no uniform irreducible-motion statement can ignore algebraic group factors.

## 3. Exact nonzero power-map energy

For f_c=c z^d over a number field, choose λ_c^{d−1}=c. The coordinate λ_c z conjugates to z^d and hhat_{f_c}(x)=h(λ_c x), by the height definition and bounded difference h(λ_c y)−h(y). The equilibrium measure at each place has radius R_c=|λ_c|_v^{-1}; at complex places it is circle Haar, at nonarchimedean places the Gauss point of that radius. For two such measures (allow different d,e and λ determined correspondingly) use logarithmic energy with kernel −log|z−w| (Berkovich Hsia kernel at ∞). The circle self and cross kernel integrals are −log R and −log max(R,S) by Jensen's elementary formula, also true for the Gauss points by their enclosing radius. Thus
[
E_v(μ_c−μ_b)=−\log R_c−\log R_b+2\log\max(R_c,R_b)
=|\log R_c−\log R_b|.
]
By product formula, half the weighted global sum is h(λ_c/λ_b); for same degree it is h(c/b)/(d−1). Nonzero finite preperiodic x is characterized by λ_c x being a root of unity, so the preperiodic sets agree everywhere if the ratio λ_c/λ_b is a root of unity and otherwise intersect exactly at 0 and ∞. The latter assertion follows by dividing the two root-of-unity conditions; for same degree it is equivalent to c/b a root of unity. This is a genuine nonzero calibration of adelic energy, not a conjecture. These maps are isotrivial in moduli. In particular, algebraic c with archimedean modulus 1 at every embedding but nonzero height (e.g. (3+4i)/5) makes all archimedean energies vanish but the adelic distance positive.

## 4. Flexible Lattès torsion translation

Let E:y²=x³−x, π:E→P¹ the quotient by ±1, and m≥3 odd. The isogenies A_0(P)=[m]P and A_T(P)=[m]P+T for T∈E[2] descend to maps on P¹ since T=−T. Their squares are [m²] because (m+1)T=0. Thus their canonical heights and equilibrium measures on the quotient coincide (canonical objects are unchanged by iteration), but their postcritical dynamics differ. To see the branch locus, e_π(P)=2 iff P∈E[2]; A_T is étale, so e_f(πP)e_π(P)=e_π(A_TP). Each point of E[2] has m² distinct preimages under A_T, exactly one in E[2]; all others give critical points. Thus the critical values are π(E[2]), exactly the postcritical set, with A_0 fixing those four points and A_T for T≠0 acting by two disjoint transpositions. Consequently these maps are not conjugate. The same construction works for any complex elliptic curve and any such torsion translation. It does not identify exceptional Lattès with generic rational maps; it exhibits the precise additional branch marking that survives the equilibrium quotient.

## 5. Exact quotient-cycle return holonomy and Frobenius holonomy

The quotient w=z^m of §1 is independent of twist: it has return map B_a(w)=w(w+a)^m. Let nonzero w have exact B-period ℓ, working in characteristic zero or finite characteristic prime to m. Its cycle contains no zero, so
[
η=\prod_{j=0}^{ℓ−1}(B_a^j(w)+a),\qquad η^m=1.
]
The equality follows by multiplying the successive ratios B(w_j)/w_j. Since g_ζ(z)=ζ z(z^m+a), direct iteration shows g_ζ^ℓ(z)=ηζ^ℓ z for every lift. Any return period must be a multiple of ℓ by projection; the least such multiple fixing z is ℓ k with k=ord(ηζ^ℓ). Thus the mℓ points over the cycle decompose into exactly m/k cycles of length ℓk. As ζ varies with gcd(m,ℓ)=1, ηζ^ℓ runs once through μ_m, so precisely φ(s) twists give k=s for s|m. In general it runs through a coset of μ_{m/gcd(m,ℓ)}, each gcd(m,ℓ) times.

For a,w∈F_q, w≠0, m|q−1, the Frobenius acts on the fiber by z↦z^q=w^{(q−1)/m}z, a root-of-unity factor independent of the lift. Its order is exactly the degree of each lift over F_q. Thus the quotient's periodic holonomy and its Galois-fiber holonomy are distinct typed marks, computable without reconstructing the original period or point from an unmarked equilibrium measure. This is a complete finite-cycle transfer theorem, not a conjectured universal statistical distribution.

The classical rotational same-Julia-set mechanism is not new (see the literature discussion in [Ye, arXiv:1211.4303](https://arxiv.org/abs/1211.4303)). The point of §§1 and 5 is to exhibit its simultaneous all-place finite-iterate, parameter-current, period and Frobenius consequences in an explicit family; the exact novelty of this combined formulation is subject to independent review.
