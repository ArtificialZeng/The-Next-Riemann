# Exact adelic height-gap and loss of archimedean control in a stable hyperbolic component

## 1. Typed objects and conventions

For even integer d≥2 put f_c(z)=z^d+c. At a place v of a number field containing c and x, with the usual absolute value and local-degree weights, define
[
G_{c,v}(x)=\lim_{j\to\infty}d^{-j}\log^+|f_c^j(x)|_v,qquad
\widehat h_c(x)=\sum_v n_v G_{c,v}(x).
]
The definition is on finite points; infinity is excluded in all minima below. The normalized Green potential extends to the Berkovich affine line, its equilibrium probability is μ_{c,v}. All these objects exist; the marked affine coordinate is part of the data. Global canonical heights of preperiodic points vanish by the functional equation. On the archimedean side use the filled set K_c={bounded orbit}; the marked critical bifurcation current is dd^c G_{c,∞}(0). For this unicritical polynomial it is the sole finite critical activity current (multiplicity d−1 in the unnormalized total).

## 2. Exact denominator law (sharp)

Let c_0=−1, c=−1+a/b, with integers 0<a<b, gcd(a,b)=1. Write δ=a/b. Then
[
\inf_{x\in\overline{\mathbb Q}}(\widehat h_{c_0}(x)+\widehat h_c(x))
=\tfrac1d\log b,
qquad
\widehat h_c(0)=\tfrac1d\log b.
]
Every finite preperiodic point of either polynomial has height at least (log b)/d for the other; their finite preperiodic sets are disjoint. In fact at any prime dividing b the local filled sets are disjoint, and the lower bound is pointwise at every extension of that place.

**Proof.** For p|b let R=|c|_p^{1/d}=p^{v_p(b)/d}>1. If |x|_v<R then |f_c(x)|_v=R^d, and after this step all radii are successively raised to d; hence G_{c,v}(x)=log R. If |x|_v>R the same escape mechanism gives G_{c,v}(x)=log|x|_v. If |x|_v=R, the value is nonnegative. The integral monic f_{−1} has G_{−1,v}(x)=log^+|x|_v, so the sum is ≥log R in all three cases. At other places both terms are nonnegative. Local degree weights over a rational prime sum to 1 even for a varying extension containing x. Sum to obtain the lower bound. For x=0, both real orbits stay in [−1,0]: even d and c∈[−1,0] give f_c([c,0])⊂[c,0] since |c|^d≤|c|. At all primes q∤b both polynomials have integral coefficients and x=0 integral, hence zero local heights; at p|b the first term is zero and the second is log R. This proves equality. If a finite point is preperiodic its canonical height is zero, giving the disjointness and cross-height inequality. More directly, local bounded orbits for f_{−1} require |x|≤1, and for f_c require |x|=R. ∎

No global equidistribution or late-2026 theorem enters the proof. This is a moving-denominator, fixed-degree example (over Q itself), not a growing field-degree artifact. In particular the point 0 is preperiodic for f_{−1}, not for f_c.

## 3. Quantitative cross-height rigidity for all preperiodic points

For each fixed d even, let D=d3^{d−1}>1 and κ=log d/log D. Uniformly in a,b and in every finite f_{−1}-preperiodic x, and symmetrically for finite f_c-preperiodic y,
[
\frac{\log b}{d}\le\widehat h_c(x),\widehat h_{−1}(y)
\le \frac{\log b}{d}+C_d\delta^{\kappa}.
]
Indeed, finite-place terms in the cross heights are exactly (log b)/d: at good places both orbit sets lie in the unit disk; above b a bounded orbit for f_c lies on radius R whereas a bounded orbit of f_{−1} lies in the unit disk. Every complex bounded orbit of either polynomial lies in |z|≤2, since |c|≤1 and r^d−1>r for r>2. Starting at z in one filled set, compare the other orbit for j steps with the bounded one. While the error e_j≤1 the other orbit lies in |z|≤3, and |u^d−v^d|≤D|u−v|. Thus e_j≤δ(D^j−1)/(D−1). For N=floor(log(1/δ)/log D), this is ≤1, so the other orbit at time N stays in |z|≤3. For either parameter G(z)−log^+|z| is bounded above by log 2/(d−1): the upper inequality log^+|z^d+c|≤d log^+|z|+log 2 iterates to that bound. Functional equation therefore gives G(z)≤d^{-N}(log 3+log 2/(d−1))≤C_d δ^κ. Average over all archimedean embeddings. ∎

The same estimates integrate against each other's equilibrium measure, supported on the filled set. In the monic capacity-one normalization define the cross-potential functional
[
I(f,g)=\sum_v n_v\int G_{g,v}\,d\mu_{f,v}.
]
At bad p, μ_{f_{−1},p} is the Gauss point mass and G_{c,p} there is log R; conversely μ_{c,p} is supported on the Berkovich radius-R shell and G_{−1,p}=log R there. At good places both measures are Gauss. These facts follow from the local escape formulas and the standard potential characterization of the equilibrium measure. Thus both oriented integrals lie in [log b/d, log b/d+C_d δ^κ]. In the usual monic normalization this is the canonical-height cross pairing (a convention with factor two multiplies both sides). At archimedean places only the cross-potential tends to zero. This quantitative blindness is therefore stronger than equality of a scalar activity current on a stable open set.

## 4. An actual open stable parameter disk

Let r=1/8. At c=−1 the map f_c² fixes 0 with derivative zero. Uniformly on |z|≤r its image lies strictly in that disk since |f_{−1}²(z)|≤d r^d(1+r^d)^{d−1}<r, and its derivative has norm ≤d²r^{d−1}(1+r^d)^{d−1}; for d=2 this is less than 0.51 and for d≥4 it is also <1 (use (1+r^d)^{d−1}≤exp((d−1)r^d) and d²r^{d−1}≤16/512). By continuity on the compact disk, a complex neighborhood U_d of −1 has f_c² mapping the disk strictly into itself with derivative <1. Iteration converges to an attracting two-cycle near 0 and −1; the finite critical point 0 belongs to its basin. Infinity is superattracting. Thus U_d is contained in the hyperbolic locus, and G_{c,∞}(0)=0 identically there. The critical activity current vanishes on U_d. In particular c=−1+1/b is eventually within this single neighborhood, yet the preceding exact sum-height minimum tends to infinity as log b/d. The complex cross-energy tends to zero. We may also choose arbitrary reduced fractions a/b within U_d.

These are distinct moduli points, not a coordinate-change trap: nonzero c gives only the totally invariant point ∞ (a finite one would have to be the unique finite critical point 0, not fixed); conjugacy must be affine. Comparing the leading and z^{d−1} coefficients forces it to be z↦u z with u^{d−1}=1. Thus distinct negative real c of unequal absolute value are nonconjugate. Both maps are nonexceptional in this neighborhood: power maps have a fixed finite critical point, Chebyshev polynomials have no finite attracting superattracting two-cycle, and Lattès maps have no exceptional point.

## 5. Gate consequence and typed boundary

A uniform upper bound on global energy in terms of *only* complex parameter distance, fixed degree, and complex hyperbolic stability is false in this actual non-isotrivial one-parameter family. The same is true for any bound that is locally bounded near (−1,−1) in those data, or any requirement that the global minimum of the sum of heights vanish continuously on the complex diagonal. Conversely, a proper mixed formulation needs arithmetic compactness (denominator/height control) or local terms at the escaping primes. There is no contradiction with classical adelic equidistribution, which concerns global small heights, not archimedean stability. This theorem does not assert that density of hyperbolicity, a qualitative statement, logically fails to imply any arithmetic conjecture. It rules out a specific cross-world reconstruction mechanism, not every possible central axiom.

References for the standard equilibrium/height framework: Baker–DeMarco, *Preperiodic points and unlikely intersections*, https://arxiv.org/abs/0911.0918; Petsche–Szpiro–Tucker, *A dynamical pairing between two rational maps*, https://arxiv.org/abs/0911.1875. The exact elementary denominator formula and uniform all-preperiodic comparison above are the contributions here; independent priority review remains necessary.

## 6. Equal-radius wall: exact intermediate-scale local gap and global attainment

The previous example separates filled-set radii. A stronger mechanism works even when both bad-place radii are identical.

**Local theorem.** Let v be nonarchimedean, c,c' have |c|=|c'|=R^d>1, and let Δ=|c−c'|>R. On finite points of an algebraically closed complete field,
[
\min_z(G_{c,v}(z)+G_{c',v}(z))=\frac{\log Δ}{d}.
]
If |z|<R or |z|>R, both Green values equal log R or log|z| respectively, hence their sum is at least 2log R≥log Δ/d. If |z|=R, the two first images differ by c−c'; at least one has radius ≥Δ>R, giving the lower bound by the escape formula. To attain it, take a fixed point x of f_c, satisfying x^d−x+c=0. Ultrametric domination shows every such root has |x|=R (otherwise either c or x^d dominates all other terms). Then f_{c'}(x)=x+(c'−c) has norm exactly Δ; G_c(x)=0 and G_{c'}(x)=log Δ/d. The same cross-value is attained at *every* point of the filled Julia of either map because its first image has radius R, and the opposite image therefore has radius Δ. This proves disjointness despite identical radial profiles.

**Exact rational global model at arbitrary intermediate scales.** Fix an odd prime p, positive integer m, and integer k with m<k≤dm. Set
[
x=-p^{-m},\qquad c=x-x^d,\qquad c'=c-p^{-k}.
]
Both rational coefficients have denominator exactly p^{dm}: the numerators are units mod p when k<dm, and −2 rather than −1 mod p at k=dm (p odd). Thus both bad radii are exactly p^m, whereas Δ=p^k lies at any prescribed integral scale strictly between R and R^d, including the upper endpoint. The local theorem gives the global lower bound k(log p)/d. At the rational x, f_c(x)=x; since d even, −1≤c'<x<0 and f_{c'}([c',0])⊂[c',0], so the archimedean height of x for either map is zero. At all other finite places x and both coefficients are integral. Therefore
[
\min_{z\in\overline{\mathbb Q}}(\widehat h_c(z)+\widehat h_{c'}(z))
=\frac{k}{d}\log p.
]
The same uniform two-sided bound on cross heights of *all* finite preperiodic points as in §3 holds with principal value k log p/d and error ≤C_d p^{-kκ}, by the identical archimedean comparison with displacement p^{-k}. Both parameters tend to 0 when m→∞, so for large m they lie in one stable hyperbolic neighborhood of the power parameter 0 (map a small disk strictly into itself with derivative <1, attracting the unique finite critical point). For these nonzero parameters the finite critical point is not a fixed point; the actual maps are nonconjugate and not power maps, and a finite attracting fixed point rules out Chebyshev. This is a sharp genuinely two-map arithmetic obstruction even with the same denominators and bad radii, not just different reduction profiles. It does not derive a dynamical Lehmer bound or a new century pillar.

When Δ≤R the proof no longer yields disjointness or a positive lower bound; subsequent iterates, not just the radii and the one-step offset, determine the gap. This is a precise boundary of this local argument.
