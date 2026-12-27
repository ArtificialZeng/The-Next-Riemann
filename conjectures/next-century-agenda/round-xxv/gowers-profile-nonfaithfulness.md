# Complete scalar Gowers profiles cannot detect progression-freeness

**Status:** exact unconditional counterexamples in fixed odd characteristic, plus dense graphon/phase-sensitive context elsewhere in this round. The complete Gowers norm profile (as a list of numbers) is distinguished from the uniformity metric on differences, and from cube statistics with mixed arguments, phase, or localization. No claim against the generalized von Neumann inequality or the inverse theorems. Priority of these explicit pairs is not certified.

## 1. Strongest pair: all orders, exact Fourier power and all difference energies, opposite AP status

In F₂₃ take

    A={0,1,2,4,7,15},   B={0,1,3,4,9,11}.

Define c_S(h)=|S∩(S−h)|. Direct subtraction of every distinct pair gives, for BOTH sets,

    c(0)=6; c(h)=2 for h∈{±1,±2,±3,±8};
    c(h)=1 at all other nonzero h∈F₂₃.

Thus they have identical pointwise difference autocorrelation and complete Fourier power spectrum by finite Fourier inversion. In particular every higher autocorrelation energy Σ_h c(h)^r and the Kelley–Meka U^{2,r}-type norms of this autocorrelation agree with the same normalization. The same holds for all iterated convolutions of their *difference* autocorrelations; ordinary sum convolution need not agree in this example. In contrast, the eight nontrivial ordered 3APs of A (start, increment) are exactly

    (0,1),(0,2),(0,15),(1,3),(2,22),(4,21),(7,8),(7,20),

and B has none. These claims are verified directly by the six-point lists (the supporting script enumerates all differences and increments); no asymptotic or search heuristic is used in their proof.

**All-order cube lemma.** Let S be any subset of an abelian group of odd prime order p with every nonzero difference occurring at most twice. For an unordered distinct pair T={x,y}⊂S, choose orientation d=y−x. The number of shifts h with T+h⊂S equals c_S(d)≤2, including h=0. If there is a second shift h≠0, the union R=T∪(T+h) is absorbing under adding a new cube direction: if R+u⊂S then T+u⊂S, so u=0 or h. For u=h, the pair T+2h would also have to be one of T,T+h. Neither equality is possible: a nonzero translation in odd prime order cannot fix a two-element set, and 2h≠0. Hence only u=0 is allowed for R. If c_S(d)=1, T itself is absorbing. (Here absorbing means only the direction 0 preserves subset membership.)

A k-dimensional affine cube begins at a singleton and grows its vertex-support T by T↦T∪(T+h), each step choosing h∈F_p. A cube entirely in S either has all increments 0 (|S| possibilities), or at the first nonzero increment has an oriented distinct pair. If ℓ directions remain, a repeated-difference pair has ℓ+1 choices for its future sequence (all 0, or one jump in any one of the ℓ places, then zeros); a single-difference pair has one. This counts ordered cube parameters including degenerate cubes, which is exactly the Gowers norm definition. If n₂ is the number of ordered distinct pairs whose difference has multiplicity two, n₁ the number with multiplicity one, then

    C_k(S)=|S| + n₂ k(k+1)/2 + n₁ k.                          (1)

For A and B above, n₂=16,n₁=14, so C_k=8k²+22k+6 for every k≥1. For the real indicators the conjugations in the Gowers product have no effect, hence

    ||1_A||_{U^k}^{2^k}=||1_B||_{U^k}^{2^k}=(8k²+22k+6)/23^{k+1}.

This is exact equality of the entire infinite raw profile, not a finite list test.

Consider the tensor powers A^n,B^n⊂F₂₃^n. Density, Fourier magnitudes and pointwise autocorrelation factor and coincide. Every scalar Gowers norm is multiplicative for tensor products by independence of cube parameters, hence the whole profile agrees exactly. The total ordered progression count factors as well: A has 14 including trivial, B has 6. Thus

    # nontrivial 3APs(A^n)=14^n−6^n,  # nontrivial 3APs(B^n)=0.

The sets are actual unweighted subsets of fixed odd characteristic with identical raw Gowers norms and Fourier powers for every dimension, yet **one is progression-free and the other is not**. Densities here are (6/23)^n. To keep density fixed, lift instead A×F₂₃^{n−1}, B×F₂₃^{n−1}; all identities of the raw profile and power spectrum persist, and normalized 3AP densities differ by exactly 8/23². The trivial-difference counts cancel; the lifted B need not be progression-free because increments in the additional coordinates can be nonzero. This separates exact progression-free status (tensor powers) from fixed positive density (lifts), not conflating them.

## 2. A half-density calibration including the centered profile

On Z/8 take C={0,1,3,4} and D={2,5,6,7}=C^c. Their centered indicators are exact negatives, so centered Gowers norms all agree, and all Fourier magnitudes (including DC) agree. Their pointwise autocorrelation agrees because c_D(h)=8−2|C|+c_C(h)=c_C(h). Ordinary sum convolution also agrees in this particular complement case, since D has Fourier coefficient equal to minus C away from frequency zero and equal at zero. No general claim of equality of sum convolution is made for the F₂₃ pair.

For raw cube counts, the unordered pairs in either set split into four ordinary pairs, one antipodal pair and one isolated pair. For C these ordinary pairs are {0,1},{0,3},{1,4},{3,4}, antipodal {0,4}, isolated {1,3}; for D they are {2,5},{2,7},{5,6},{6,7}, antipodal {2,6}, isolated {5,7}. Each ordinary pair has exactly one nonzero translation into the set in addition to zero; its union with that translate has only 0 as a legal further direction. An antipodal pair has two translations preserving itself (0,4) and no others. An isolated pair allows only 0. These statements follow by direct residue subtraction; they provide the full finite transition table. After the first nonzero direction, ℓ remaining steps allow ℓ+1, 2^ℓ, or 1 choices respectively. Each unordered pair has two orientations. Thus

    C_k=4+Σ_{ℓ=0}^{k−1}[8(ℓ+1)+2·2^ℓ+2]
       =2^{k+1}+4k²+6k+2

for both C,D. Yet ordered 3AP counts including all increments are 6 and 10 (four d=0 and two d=4 each; D has one more for each d=1,3,5,7). Hence after pulling back to Z/8×F_p^n, p odd, both centered and raw full profiles remain identical, and distinct 3AP densities differ asymptotically by 4/64=1/16 (nondistinct triples require the extra coordinates of the increment to vanish, a proportion O(p^{-n})).

For a simpler fixed odd-prime half-density **weighted** construction, take a nonzero linear map π:F_p^n→F_p and f=1_{π=0}−1/p. Then w_±=1/2±ε f, 0<ε≤1/2, lie in [0,1], with mean 1/2. Their centered profiles, Fourier powers, pair correlations agree. For independent uniform x,d any pair of π(x),π(x+d),π(x+2d) is jointly uniform (p odd); the three-fold centered expectation is (p−1)/p³ using the common-zero probability 1/p². Hence the AP density is 1/8±ε³(p−1)/p³, a constant gap at fixed p. This weighted example is not needed for the unweighted F₂₃ result but isolates the elementary odd correlation mechanism.

## 3. What the counterexamples do and do not rule out

A complete list of scalar Gowers norms is not a sufficient invariant for exact 3AP status, even together with every autocorrelation energy and full Fourier powers in odd characteristic. This does not refute controlling counts by the *norm of a difference*, or bounding progression excess by a uniformity norm, or using a structured inverse theorem; the counterexamples have non-negligible structured components. Localized and oriented correlations (e.g. phases of Fourier coefficients in the triple product) necessarily carry information discarded by the scalar profile. Inverse theorems naturally give such structured information, rather than a single number. No impossibility for all enhanced deformation laws is claimed.

The 2025–26 literature boundary matters. Kelley–Meka's 3AP density result, subsequent [quantitative improvements](https://arxiv.org/abs/2309.02353), and [March 2026 Improved Bounds for 3-Progressions](https://arxiv.org/abs/2603.27045) concern density upper bounds via sifting/structure, not exact inference from a norm profile. [Leng–Sah–Sawhney on five-term progressions](https://arxiv.org/abs/2312.10776) use strengthened inverse Gowers results; [Peluse, ICM 2026, Reasonable Bounds in Polynomial Szemerédi](https://epubs.siam.org/doi/10.1137/25M1806259) surveys degree-lowering/concatenation methods; neither is contradicted by these examples. Higher-energy methods (e.g. [Shkredov 2026](https://doi.org/10.1016/j.jnt.2025.09.018)) may use mixed/local data beyond the even statistics matched here. Moreover the [September 2026 Sidorenko counterexample](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026), with [formalization statement](https://github.com/openai/math/blob/main/lean/docs/161.md), reports an actual bipartite graph on 35 vertices and 66 edges refuting the unrestricted assertion. Thus we do not present universal Sidorenko positivity as a currently open target or smuggle it into a new conjecture; any further classification must confront this result. We do not independently reprove their counterexample here.

### General sparse-difference class and a centered odd-characteristic variant

The all-order cube lemma works unchanged in any finite abelian group with no nonzero 2-torsion (the stabilizer of a two-point set remains trivial). If |S|=s and R=#{h≠0:c_S(h)=2}, the number of ordered distinct pairs with repeated difference equals 2R, the remainder s(s−1)−2R. Consequently

    C_k(S)=s+s(s−1)k+R k(k−1)

for every k≥0 under c_S(h)≤2. Thus in this sparse-difference class the complete raw cube profile is already determined by size and the additive energy Σ c(h)² = s²+s(s−1)+2R, yet the 3AP status can vary. This is a general structural collapse theorem, not just enumeration of one pair. For the F₂₃ pair we deliberately do not assert equality of centered U³ or other centered profiles. An odd-characteristic weighted example with equal *centered* profiles and full Fourier powers can also be made from it: put h(y)=1_{y=0}−1/23, f_A(x,y)=1_A(x)h(y), f_B analogously. Both have mean zero, and exact centered profiles and power spectra agree by tensor multiplicativity. For w_A=1/2+ε f_A, w_B=1/2+ε f_B, pair terms match by autocorrelation equality, whereas the progression density difference is ε³ (8/23²)(22/23³)≠0. The tensor-product formula for independent progression variables proves this directly. This weighted example and the actual unweighted progression-free tensor powers are distinct claims.
