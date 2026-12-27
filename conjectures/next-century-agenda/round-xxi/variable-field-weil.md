# Variable-field Weil certificates: discriminant, fixed-field compactness, and an explicit d=3 transfer

27 December 2026. Original quantitative transfer and exact lattice calculations, with the algebraicity and effectiveness inputs expressly attributed. We do not claim to determine the least algebraic multiplier or signed degree in d=2, d=3, or arbitrary d. The main CCNR conjecture remains open.

## 1. The Round XX family has split discriminant for every d

Use the notation of [Round XX](../round-xx/weil-determinant-calibration.md): R is the power-basis order in the totally real S4 quartic field F, s²=−d, Λ=R⊕sR, and
\[
 E(a+sb,a'+sb')=\operatorname{Tr}((ab'-a'b)/f_t'(t_0)).
\]
Let T denote the symmetric unimodular trace matrix from that round. In the K-basis of the four power-basis vectors from R, the Hermitian form in van Geemen's convention is
\[
 H(x,y)=E(x,sy)+sE(x,y),\qquad H_{ij}=T_{ij}.
\]
Thus det H=1, and in fact T is integrally hyperbolic U⊕U (the explicit integral basis change in Round XX works for every d), so it is split, not merely norm-equivalent to discriminant one. This is the **Hermitian discriminant**, distinct from the quadratic-field discriminant and the degree-eight CM field discriminant. The result is uniform even at the variable-d simple cusp. For each fixed d the marked polarized K-lattice is independent of t after an integral change of basis; its compatible complex structures with balanced K signature form one connected marked Hermitian symmetric domain of type U(2,2).

The integral Weil-plane basis is the one proved in Round XX:
\[
 \eta=\bigwedge_{j=1}^4(u_j+s v_j)=A+sB,
 \quad \|aA+bB\|_\theta^2=8(d^2a^2+db^2).
\]
In particular for d=2, the squared norms of A,B are 32,16; for d=3 they are 72,24.

For comparison in the maximal quadratic order write \(\tau=a+ib\), b=√|Δ_K|/2>0, with \(O_K=\mathbb Z+\tau\mathbb Z\); construct the principal lattice R⊕τR using the same cross trace form. If \(\eta_\tau=\bigwedge(u_j+\tau v_j)=P+\tau Q\), then the coefficient of the all-u monomial and coefficient of a single-v monomial show that P,Q form a saturated integral plane. In an orthonormal embedding basis the determinant eigenform has squared L² norm \((2b)^4\) (principal volume one); its real and imaginary parts are orthogonal and each has half that squared norm. Consequently
\[
 \|Q\|^2=8b^2,\quad \|P\|^2=8b^4+8a^2 b^2,\quad
 \langle P,Q\rangle=-8ab^2.
\]
Equivalently the norm of the class xP+yQ is \(8b^2(b^2x^2+(y-ax)^2)\) under the square root. This explicitly distinguishes a maximal order from the possibly nonmaximal order used in Round XX. For τ=ζ=(-1+i√3)/2 this basis differs from the real/imaginary basis by the parity condition below.

## 2. A fixed-d theorem for actual algebraic cycles, non-effective in d

**External algebraicity input:** Markman [arXiv:2502.03415v2, Theorem 1.5.1 and Corollary 1.6.1](https://arxiv.org/abs/2502.03415) proves algebraicity for split Weil sixfolds, and derives algebraicity of Weil classes on all abelian fourfolds using Schoen degeneration. In particular rational Hodge holds on these fourfolds. See also the [2026 ICM account](https://epubs.siam.org/doi/full/10.1137/25M1803796). We use this theorem as an attributed input, not an independently repeated proof of its 96-page construction. No 2026 conjectural preprint is needed here.

**Proposition.** For every fixed d in this split marked principal K-lattice family there exist integers m_d>0 and finite C_d (uniform over t and all points of this connected marked domain) with
\[
 D_{\theta,m_d}(aA+bB)\le m_d C_d\|aA+bB\|_\theta.
\]
Proof: for one marked integral class A, let L_{m,N} be the locus where mA has a signed effective integral certificate of total θ-degree ≤N. Relative Chow spaces of effective surfaces of bounded degree using a fixed power of the principal polarization are proper; the subset of pairs with prescribed difference in marked cohomology is locally a union of components, hence closed analytic, because cohomology is locally constant in continuous cycle families. Proper mapping gives a closed analytic image. These local images glue over the marked parameter domain. Rational algebraicity at every point means the countable union over positive integers m,N covers this domain. Baire implies one L_{m,N} has interior, hence equals the entire connected domain by analyticity. Repeat for B, clear two multipliers by their least common multiple, and add signed certificates. The fixed orthogonal norm formula bounds the weighted coefficient sum by a finite constant times the harmonic norm. This proof gives no numeric m_d or C_d. It applies also to d=2, thus actual algebraic finiteness uniformly on its marked family, not merely positivity of a formal class.

Since a nonzero class in the Round XX integral Weil lattice has norm at least √(8d), only finitely many squarefree d enter any fixed upper norm cutoff. Combining the finitely many constants and denominators yields a norm-cutoff-dependent (not linear, not computable by this argument) witness bound for these families, uniformly in t. It does not imply CCNR with its single fixed multiplier and linear rate across d. Neither global generation of deformed secant sheaves with a uniform degree bound nor an effective cycle-extraction estimate follows from the bare Chern character algebraicity. Those are the missing quantitative steps. Koike's [Prym theorem](https://arxiv.org/abs/math/0211304) concerns Q(i), not Q(√−2); it cannot supply a numeric d=2 bound.

## 3. Explicit d=3: Schoen surface in type (1,1,3,3)

Here we get actual numeric bounds transfering the classical surface, not just the preceding abstract proposition. Start at the decomposable reference J×J for a genus-two Jacobian J. Put θ1,θ2 the factor principal classes, σ the addition-map mixed class, and let Ω_J be the unimodular symplectic form on H1(J). The Weil polarization
\[
 θ_S=2θ_1-σ+2θ_2
\]
has homology matrix P⊗Ω_J for P=[[2,−1],[−1,2]] and Pfaffian 9. The homology action of ζ=(-1+i√3)/2 is M=[[-1,1],[-1,0]], satisfying MᵀPM=P. Van Geemen's [2022 paper, §6.2](https://arxiv.org/abs/2108.02087) records Schoen's effective deformed surface from [Schoen, *A family of surfaces constructed from genus 2 curves*, 2007]: on the reference,
\[
 c=[\Delta_J]+[C\times C]
   =\tfrac12(θ_1+θ_2-σ)^2+θ_1θ_2 .
\]
Its effectiveness persists on the connected marked Weil domain: the classical deformation gives a nonempty open of effective cycles of this flat cohomology class; the closed analytic relative Chow locus of degree-fixed cycles is then the entire connected domain. This uses a genuine deformed surface theorem, not effectiveness only at the decomposable reference.

Let δ=√−3, η_S=(ζ²θ1+ζσ+θ2)²/2 be the determinant eigenform, which is also the wedge of the four forms ζ dx_j+dy_j in a symplectic basis on the two copies (with their natural exterior orientation). Set a=Re η_S, b=Im η_S/√3 and λ=a+3b. Expansion using ζ²+ζ+1=0 gives
\[
 c=θ_S^2/6-a/3-b,\qquad 2λ=θ_S^2-6c.
\]
The primitive Weil forms wedge trivially with θ_S. Since θ_S^4=216[pt], deg c=36 and the displayed signed certificate of 2λ has degree 216+6·36=432. Effective θ_S² is obtained by intersecting general translated ample divisors (or general translates of a fixed effective ample divisor).

The metric at the reference has two-copy factor P, so the squared pointwise norm of each eigenform with coefficients (ζ,1) is \((\bar ζ,1) P^{-1}(ζ,1)^T=1\), and it is Hermitian orthogonal to the conjugate eigenform. Volume is nine; η_S squared L² norm is nine, giving
\[
 \|a\|^2=9/2,\quad\|b\|^2=3/2,\quad\langle a,b\rangle=0,\quad\|λ\|^2=18.
\]
These quantities remain fixed throughout the marked compatible Weil domain, by transitivity of the real unitary group on compatible structures and preservation of the pairing (the group acts on the determinant line by a unit phase). Alternatively primitive middle classes have star +1, so the norms are their fixed cup products.

The scalar ζ is an integral polarized automorphism, and η_S is multiplied by ζ⁴=ζ. Thus λ rotates to λ'=a−3b and then λ''=−2a, and all three rotated 2λ certificates have cost 432. The integral Weil plane is \(\{s a+t b:s,t\in\mathbb Z,\ s\equiv t\pmod2\}\): in the ordered exterior expansion, coefficients are the three powers of ζ, with values 1 or (−1±i√3)/2. Taking real/imaginary parts makes the parity condition necessary and sufficient. A basis is v=a+b, w=a−b with Gram [[6,3],[3,6]]. The adjacent hexagon directions λ=2v−w, λ'=−v+2w (and their negatives/rotates) have index 3 in this lattice. Every integral u lies in the nonnegative real span of two adjacent signed directions, with coordinates in (1/3)Z, whose sum is at most \(\|u\|/(\sqrt{18}\cos(π/6))\). Multiplying by 6 clears coefficients relative to the 2λ certificates. Therefore
\[
 D_{θ_S,6}(u)\le 6\cdot24\sqrt6\,\|u\|.
\]
This is a numeric upper bound, not a minimal denominator. In particular u=2b satisfies 6u=2λ−2λ', with signed cost 864.

## 4. Transfer to the exact original simple principal d=3 family

First pass to the maximal-order principal codifferent lattice Λ_P=R⊕ζR with the principal trace form E_P. Its Hermitian form for δ=1+2ζ is 2T, thus after the integral hyperbolic basis from Round XX, 2U⊕2U. In the K-basis f_i=(u_i,0) of the Schoen lattice (u_i a symplectic basis of J's homology), δ f_i=(-u_i,-2u_i). Hence E_S(f_i,δ f_j)=0, E_S(f_i,f_j)=2Ω_{J,ij}; the Hermitian matrix is 2δΩ_J. On each hyperbolic pair the map diag(1,−δ) of K-modules satisfies
\[
 \begin{pmatrix}1&0\\0&-\bar δ\end{pmatrix}
 \begin{pmatrix}0&2δ\\-2δ&0\end{pmatrix}
 \begin{pmatrix}1&0\\0&-δ\end{pmatrix}=6U=3(2U).
\]
Both pairs together give the integral isogeny f from the maximal-order principal family to the corresponding marked Schoen domain (transport complex structure via the map). Its K-linear determinant is (−δ)²=−3, its rational determinant/index is 9; f*θ_S=3θ_P. It takes the determinant form to −3η_P up to a unit phase due to the choice of basis. This phase preserves the integral lattice, and may be absorbed by choosing the corresponding u_S. The norm of η_P is 3, by the maximal-order formula in §1. Pullback of middle forms multiplies the L² norm by √deg f=3 when comparing these conformally related metrics (middle-degree norm is metric-scale invariant); each effective codim-2 degree is multiplied by deg f/3²=1. The previous bound therefore gives
\[
 D_{θ_P,18}(u)\le18\cdot8\sqrt6\,\|u\|_{θ_P}.
\]

Finally include Λ_orig=R⊕δR in Λ_P=R⊕ζR. It has index 2⁴=16. The identity isogeny h pulls back θ_P to 2θ_orig, and η_P to η_orig (replace τ-coordinate by twice the old δ-coordinate and the real coordinate by their sum). Thus both the middle L² norm and codim-2 degree multiply by 4. The original saturated plane has basis A=Reη_orig, B=Imη_orig/√3, while the maximal-order integral plane has the parity condition. For every integral original u, 2u is the pullback of an integral maximal-order class. Apply the m18 certificate to that class, yielding
\[
 \boxed{D_{θ_{t,3},36}(aA+bB)\le36\cdot8\sqrt6\,\|aA+bB\|_{θ_{t,3}}.}
\]
In particular D_{θ,36}(B)≤3456 (the u=2b certificate on the Schoen model costs 864; the first pullback preserves degree and the second multiplies it by four). This is a genuine non-divisor-generated CM calibration on the exact Round XX family, uniform over its unbounded quartic/degree-eight field discriminants. It does not assume the generic Schoen fourfold is CM: the marked domain transfer includes the explicitly constructed simple CM points. No bound on minimum m or D is inferred from this exhibited certificate.

## 5. A matching all-d upper on the product subdomain, with m=1

There is an actual variable-field algebraic certificate on the entire decomposable subdomain in the *same* marked lattice, though not at the simple points. In the integral U⊕U marking split the complex structure into the two hyperbolic K-blocks; each block gives a principally polarized abelian surface S_i of signature (1,1) with θ_i. Write its determinant eigenform η_i=A_i+sB_i. Here A_i,B_i are integral primitive (1,1) classes, with self-pairings −2d,−2 and mutual pairing zero: the exterior computation is the two-slot version of Round XX, with det U=−1 orientation. The primitive Hermitian matrices have eigenvalues ±√d and ±1 respectively. By Lefschetz (1,1) these are divisor classes. Take k=⌊√d⌋+1. The two positive definite integral classes A_i+kθ_i and kθ_i have effective ample representatives by Riemann–Roch and Kodaira vanishing, both degree 2k. Likewise B_i=(B_i+2θ_i)−2θ_i has cost ≤8. In the fourfold the product determinant gives B=A_1B_2+B_1A_2. Multiply the two signed divisor pairs, collect positive and negative products; the θ²-degree on the product of curves is twice their degrees' product. It follows that
\[
 \boxed{D_{\theta,1}(B)\le128(\lfloor\sqrt d\rfloor+1).}
\]
This holds for every d and the entire product of the two marked (1,1) unitary domains, and matches the order of the lower bound. It is the same marked B as on the simple fourfolds, not just a superficially similar class. However the product subdomain has dimension two inside the four-dimensional marked Weil domain. A surface class becoming algebraically effective on that special subdomain does not imply openness of its relative Chow locus; specialization can lower costs. This positive control cannot be transferred to generic simple points without new cycle-deformation or correspondence arguments. For d=2 it supplies an actual numeric certificate only on this subdomain (cost ≤256 for m1), not on the simple target of §2.

## 6. Cross-field numerical comparison and precise open boundary

For the original lattice, the [companion sharp comass theorem](calibrated-cone.md) gives D_{θ,m}(B)>16m√d on every simple member (strict for actual nonzero algebraic cycles). Thus the normalized ratio by m√(8d) is strictly greater than 4√2 in every field. The following are **actual exhibited upper bounds**, except the explicitly non-effective entry.

| d | ||B||² | Multiplier with upper bound | Upper D/(m||B||) | What is known about optimality |
|---:|---:|---:|---:|---|
| 1 | 8 | 32 | 12√2 on the B direction; 24 on whole plane | Round XX upper, not least |
| 2 | 16 | finite m₂ by §2 | finite unknown C₂ | no verified numeric degree/least multiplier found |
| 3 | 24 | 36 | 8√6 | explicit actual signed degree ≤3456; not least |
| arbitrary squarefree d | 8d | finite m_d by §2 | finite unknown C_d | no bound in d from qualitative algebraicity |

The exact split discriminant does not change with d. What changes is the integral K lattice and the quantitative geometry of effective algebraic representatives. Hence a theorem of algebraicity for split Weil type, even one covering every quadratic field, cannot on its own imply the desired cross-field fixed multiplier or linear bound. The next advance must either quantify the actual effective-cycle extraction or use a genuine new algebro-geometric obstruction. The [conductor obstruction](conductor-descent.md) rules out one tempting shortcut, while the real and integral-positive cone results show why tangent-space positivity alone cannot force a superlinear counterexample.
