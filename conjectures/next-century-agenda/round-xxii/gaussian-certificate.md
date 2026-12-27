# Smaller actual Gaussian certificates and a method-optimal transfer denominator

This improves the explicit upper bound from Round XX for the Q(i) marked split domain, not the global conjectural fixed multiplier. The base effective cycle is van Geemen's classical plane cycle (Math. Z. 221 (1996), 617–631; exact class calculated in [van Geemen 2022 §6.3](https://arxiv.org/abs/2108.02087)), not Schoen's distinct Q(√−3) surface.

## 1. A degree-16 similitude improves the common m from 32 to 8

In the Gaussian hyperbolic basis of the principal marked family the Hermitian matrix is H=U⊕U, U the two-by-two exchange matrix. The classical degree48 surface class c=2θ²−2A gives a signed certificate for 2A of total degree 96 throughout the connected marked domain as in Round XX.

Use instead of the previous rational unitary map the **integral Hermitian similitude**
\[
 g=\operatorname{diag}(1+i,1+i,1,2).
\]
In the hyperbolic ordered pairs, g*Hg=2H and det_K g=4i; the determinant over Q is 16. Transport J to J'=gJg^{-1} (still compatible with H, since the positive similitude factor cancels), so g gives an isogeny f:A_J→A_{J'} of degree 16. Then f*θ'=2θ, and f*η'=4iη up to an immaterial choice of orientation consistent with the Gaussian marking. Thus pulling the actual signed 2A' certificate back gives −8B, with total degree multiplied by deg f/2²=4. This proves
\[
 \boxed{D_{θ,8}(B)\le384.}
\]
Since D_{θ,2}(A)≤96 and both norms are √8, take four copies of the A certificate and the B certificate. For every integral α=aA+bB we obtain
\[
 D_{θ,8}(α)\le384(|a|+|b|)\le 8\cdot24\|α\| .
\]
This is an actual improvement from m32 to m8 without changing normalized linear constant. No minimum over arbitrary algebraic cycles is asserted.

## 2. Sharp within the integral Gaussian polarized-similitude method

For any integral Gaussian matrix g with g*Hg=nH (n a positive integer), put det_K g=r+is. Then r²+s²=n⁴. We show **s is divisible by 4**. If n even, reducing modulo 4 forces r,s even; divide the equation by 4 and reduce again, making each divisible by 4. If n odd, work in Z[i]/2=F₂[ε]/ε², i=1+ε. Complex conjugation is the identity here. Write g=A+εB. Since H is alternating and nondegenerate mod2, the constant term A is symplectic over F₂ (n≡1), and X=A^{-1}B satisfies XᵀH+HX=0 by the ε coefficient. In a symplectic block basis its diagonal blocks are transposes, hence tr X=0 in F₂. Therefore det g=det A(1+ε tr X)=1 mod2. Expressed in r,s this means r odd, s even. Since n⁴≡r²≡1 mod8, s²≡0 mod8, yielding 4|s.

It follows that the exceptional B coefficient from any such pullback of the known 2A certificate is −2s, divisible by 8. Our g achieves exactly −8, so the improved m is optimal **within this construction**. The same holds for corresponding pushforwards: the middle determinant-line pullback is multiplication by det g and pushforward by its conjugate (since f_* f*=n⁴), so the B coefficient is 2s. This is not an integral Hodge obstruction to other cycles or more general transfers. In CM-specialized matrices there may be additional polarizations, so this method-optimal statement concerns polarized similitudes in the fixed marked H basis, not arbitrary isogenies.

## 3. Actual conductor-family bounds for all positive N (in particular primes 2,3)

Set X=A_{t,N²}, Y=A_{t,1}, with q:X→Y degree N⁴. Pull back the preceding signed certificates. Since q*θ_Y=Nθ_X, q*A_Y=A_X, q*B_Y=N B_X, and codim-two degree multiplies by N², we get
\[
 D_{θ_X,2}(A_X)\le96N^2,\qquad
 \boxed{D_{θ_X,8N}(B_X)\le384N^2.}
\]
For the full plane take m=8N. The A- and B-axis certificate costs per m||class|| are both ≤48/√8 (their norms are √8 N² and √8 N respectively); add and use Cauchy–Schwarz to get C=24 for every integral aA_X+bB_X. Unlike CCNR, the multiplier grows with N. This is a uniform *rational* linear bound after normalization, and is a polynomial norm-only bound on raw certificate size in this conductor-only family. For b≠0, ||α||≥√8 N, hence m≤2√2||α||, total raw degree ≤48√2||α||². If b=0 use m=2 and the linear A-axis bound.

| Conductor | actual exhibited B multiplier | total degree upper | normalized ratio upper |
|---:|---:|---:|---:|
| 1 | 8 | 384 | 12√2 |
| 2 | 16 | 1536 | 12√2 |
| 3 | 24 | 3456 | 12√2 |
| N | 8N | 384N² | 12√2 |

Here N=2,3 means d=N², **not** the squarefree d=2 or d=3 tested in Round XXI. None of these are asserted to be optimal actual multipliers or minimal degrees. In particular these witnesses have B coefficients divisible by every prime conductor factor, so they do not solve the user's b-unit probe. In the base family the least multiplier n₀ divides 8; combine this with the [exact conductor dichotomy and saturation theorem](conductor-saturation.md).

## 4. Why splitting a generic pulled-back plane cycle does not remove divisibility

A tempting way to divide the cohomology of q*W by N is to choose components of the inverse image of W. The generic effective plane-cycle construction does not permit it. We give the geometric reason on the open locus where van Geemen's rational map to a smooth quadric fourfold exists.

Let π:Y⇢Q⁴⊂P⁵ be the dominant rational map of a smooth projective fourfold in that classical construction; resolve it to a smooth projective birational model Ỹ→Y and a morphism π̃:Ỹ→Q. Given any finite étale isogeny f:X→Y with X connected, base change X̃=X×_Y Ỹ is smooth, connected and birational to X: over the dense birational open it is isomorphic to an open in X, and every connected component of the finite étale cover of Ỹ meets that open. The induced map X̃→Q is dominant and generically finite.

For a general plane P² lying in one ruling of the smooth quadric, its inverse image in X̃ is smooth of dimension two by transversality for the transitive SO₆ action on Q (equivalently generic smoothness of the incidence family with moving planes). It is connected by the classical Fulton–Hansen connectedness theorem: the morphism X̃×P²→P⁵×P⁵ has image Q×P² of dimension 6>5, so its inverse image of the diagonal is connected. Smooth and connected implies irreducible. It meets the strict/birational open since the morphism is dominant generically finite and the general plane is not contained in the image of its proper complement. The strict image in X is therefore the unique irreducible inverse image of the general plane cycle (on both sides take the closure of the locus of the rational map; a finite étale full inverse image cannot have a surface component supported only over a proper subset of the surface). Thus taking components of that cycle obtains no division factor on the generic-plane open. This argument invokes only classical resolution, transversality and Fulton–Hansen connectedness as external geometric theorems. It makes **no** assertion about special degenerate planes, CM points outside the map's open locus, or cycles from entirely different constructions.

This is a geometric complement to the cohomological transfer barrier, not a proof of nonexistence of intrinsic primitive B cycles. See [conductor-saturation.md](conductor-saturation.md). The key missing task is to construct a genuinely different algebraic surface with unit B coefficient, or to derive a new obstruction to all such surfaces.
