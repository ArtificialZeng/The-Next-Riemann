# Dense unitary marks, exact cycle separation and the near-trivial gap

## 1. Actual infinite-image representations

In the Hamilton quaternion realization of SU(2), put
\[
c=(1-t^2)/(1+t^2),\qquad s=2t/(1+t^2),\qquad
A_t=c+si,\ B_t=c+sj,\qquad t\in\mathbb Q,\quad0<t\le1/3.
\]
They have norm one. Their eigenvalues are \(e^{\pm i\theta}\) with \(\cos\theta=c,\sin\theta=s\). The trace \(2c\) is rational strictly between 1 and 2, hence not an algebraic integer and the eigenvalues cannot be roots of unity. Thus powers of A and B are dense in their respective axial circles. Their tangent axes i,j generate the SU(2) Lie algebra by \([i,j]=2k\), so the closure is SU(2). Likewise complex Zariski closure contains both one-dimensional complex tori (nonzero Laurent polynomials have finitely many roots); their Lie algebra spans sl2(C) by brackets, hence closure is SL2(C). This is a genuinely nonabelian, infinite-image rank-two twist, not a finite quotient.

The genus-two double-pants retraction of [surface-incidence](surface-incidence.md) gives a representation by \(a\mapsto A_t,b\mapsto B_t\); the arithmetic closed three-manifold retraction of [closed-three-manifold](closed-three-manifold.md) likewise gives one by assigning its free basis A,B,C,D,E to any chosen word data with A_t and B_t in the image. Alternatively a genus-two presentation admits \((a_1,b_1)=(A_t,B_t),(a_2,b_2)=(B_t,A_t)\) because the commutators are inverses.

In the surface example the self tower with connector \(b^m\) has
\[
{\rm tr}(A_tB_t^m A_tB_t^{-m})=2(c^2-s^2\cos(2m\theta)).
\tag{1}
\]
Indeed quaternion conjugation by \(B_t^m\) rotates i by angle \(2m\theta\) around j; multiply and take twice the scalar part. Replacing the second A by its inverse switches the minus sign to plus. At \(t=1/3\), \(c=4/5,s=3/5\), m=1 and 2 give \(674/625,\ 29486/15625\), although the single vertex trace is always \(8/5\). Also
\[
{\rm tr}[A_t,B_t]=2-4s^4,\quad t=1/3:\ 926/625.
\]
All these are real rational exact trace values.

**Equal-length separation in the same closed arithmetic H³ manifold with the same dense representation.** In the three-manifold free-boundary basis choose \(\rho(A)=\rho(B)=\rho(D)=A_t,\ \rho(C)=B_t,\rho(E)=1\). For every \(m\ge1\), the pair and self connectors \([C^m],[D^m]\) have identical lengths by (2) of that construction, and \(\rho(C^m),\rho(D^m)\) have identical conjugacy classes. Endpoint holonomies remain identical. The D^m mixed trace is \(2(c^2-s^2)\), while C^m gives (1); the difference \(2s^2(1-\cos2m\theta)>0\) since the angle is irrational modulo \(2\pi\). Thus the exact equal-length nonreconstruction is not confined to finite image or a comparison between different representations. It is an actual sequence of geodesic incidences in one fixed closed manifold. We have not proved that these towers carry positive asymptotic density.

## 2. Cycle consistency and a genuine third-order trace mark

For fibers at vertices choose unitary frames; write \(C_{ij}\) for a transport from j to i. Gauge changes \(g_i\) replace \(C_{ij}\) by \(g_i^{-1}C_{ij}g_j\); hence cycle product \(W=C_{12}C_{23}\cdots C_{k1}\) changes by conjugation \(g_1^{-1}Wg_1\). On a spanning tree the gauges can recursively set edge transports to identity; remaining edges record fundamental cycle holonomies. If the labels arise from a common consistent set of lifts, \(C_{ij}=p_i^{-1}p_j\), the cycle telescopes exactly. More generally lifting actual closed loops gives a deck element whose representation determines W; if the loop is contractible, W=I. A generic quotient cycle does not have to be contractible even though its endpoints agree in the quotient. Conversely arbitrary independent Haar edge assignment is incompatible with coherent or contractible cycles. The finite S3 model in [tensor-factorization](tensor-factorization.md) makes the inconsistency exact even with all pair marginals matched.

A further nonabelian arity obstruction works inside the same dense rank-two representation. Let \(C_\pm=A_t^{\pm1}B_t A_t^{\mp1}\). Their vector parts are \(s(j\cos2\theta\pm k\sin2\theta)\). The two triples \((A,B,C_+),(A,B,C_-)\) have identical individual traces and identical pair-product traces:
\[
{\rm tr}(AB)={\rm tr}(AC_\pm)=2c^2,\quad
{\rm tr}(BC_\pm)=2(c^2-s^2\cos2\theta).
\]
Yet their full oriented word traces are
\[
{\rm tr}(ABC_\pm)=2(c^3-cs^2\cos2\theta\mp s^3\sin2\theta),
\]
with difference \(-8cs^4\ne0\). At \(t=1/3\) the two are \(1400/3125,\ 3992/3125\), gap \(-2592/3125\). These labels are realized as words of based paths in the actual pants retract (and its closed three-manifold analogue). This is an exact path-groupoid obstruction to recovering a third-order word trace from the one- and two-word traces; it is **not** claimed that arbitrary prescribed paths can be replaced by three short orthogeodesics of prescribed lengths, nor that all pair conjugacy-invariant functions are equal. Actual cycles must retain their topological constraints.

## 3. Quantitative near-trivial dense family

The irreducible dense family above can be arbitrarily near the trivial representation. On the two specified generators,
\[
(I-A_t)^*(I-A_t)=(I-B_t)^*(I-B_t)=2(1-c)I=\frac{4t^2}{1+t^2}I.
\]
Define \(\delta_S(\rho)=\inf_{\|v\|=1}\max_{g\in S}\|(\rho(g)-I)v\|\) for a fixed finite generating set S. If its images are among A,B,1 (and include A), this is exactly \(2t/\sqrt{1+t^2}\). More generally on the fixed finitely generated group used here, generator images are fixed words in A,B; upper bound \(O(t)\) by telescoping and a lower \(\gg t\) by expressing the element mapping to A as a fixed word in S. Hence \(\delta_S=\Theta(t)\).

For the associated flat rank-two bundle \(E_t\) on the fixed closed manifold, the lowest connection Laplacian eigenvalue \(\lambda_1(E_t)\) satisfies
\[
c_M t^2\le\lambda_1(E_t)\le C_Mt^2 \qquad(t\downarrow0)
\tag{2}
\]
with strictly positive constants independent of t (but dependent on this manifold, retraction and generating words). Proof: choose a finite good cover with fixed parallel frames based along given paths, connected overlaps, and constant transition matrices \(G_{ij}\) given by fixed words. Local Poincaré for a smooth section u with local average vectors \(v_i\) gives \(\|u_i-v_i\|_{L^2(U_i)}\le C\|\nabla u\|_{L^2(M)}\). On each overlap of positive volume, integration gives \(|v_i-G_{ij}v_j|\le C\|\nabla u\|\). Choose a finite overlap loop representing the element mapping to A; telescope these estimates using unitary matrices, yielding \(|(I-A_t)v_0|\le C\|\nabla u\|\), up to simultaneous conjugacy. Thus \(t|v_0|\le C\|\nabla u\|\), and all \(v_i\) are bounded via connected overlap chains. Summing local estimates gives \(\|u\|\le C t^{-1}\|\nabla u\|\), proving the lower Rayleigh bound. For upper bound choose a smooth partition of unity and a common unit vector in each frame. Its patched section in chart j equals \(v+O(t)\) and has \(\nabla=O(t)\), since all fixed transitions differ from identity by \(O(t)\) and the derivatives of weights sum to zero. The Rayleigh quotient is \(O(t^2)\). Compactness gives discrete lowest eigenvalue, positive since no holonomy-invariant vector. This proves (2).

Mixed trace contrasts vanish even faster: \(\|[A_t,B_t]-I\|=2s^2=8t^2/(1+t^2)^2\); the trace gap in the equal-length dense tower for fixed m=1 is \(4s^4=\Theta(t^4)\). The third-order trace gap above is \(8cs^4=\Theta(t^4)\). In the surface spectral normalization (2) produces near-leading exceptional parameters \(s_\lambda=\tfrac12+\sqrt{1/4-\lambda_1}=1-\Theta(t^2)\) for small t. Consequently a family of dense representations cannot be assumed to share a fixed positive spectral gap, uniform quantitative signal, or uniform error ignoring near-leading contributions. Neither generator displacement nor connection-Laplace gap is automatically the precise Pollicott–Ruelle resonance/mixing gap; such a transfer would need a separate theorem. This respects Round XLV's moving-holonomy determinant hazard, and does not claim a determinant approximation or Fried identity.

All displayed quaternion traces, norms, gauge transformations and coherent cycle identities are verified using exact standard-library arithmetic.



## 4. Fixed infinite image also has an antecedent: compact-extension mixing

The finite-quotient perpendicular proof does not directly apply to an infinite image, but one must not equate infinite image with a new mixing conjecture. For a fixed representation \(\rho:\Gamma\to K\) with \(K=\overline{\rho(\Gamma)}\) compact and \(G=SO_0(n,1)\) (pass to the appropriate orientation-preserving isometry group), form the compact bundle
\[
Y=\Gamma\backslash(G\times K),\qquad \gamma(g,k)=(\gamma g,\rho(\gamma)k).
\]
Right translation by G on the first factor preserves the probability measure induced by Haar. This G-action is ergodic: a right-G-invariant L² function lifts locally to a function constant in the g-coordinate (translation invariance and Fubini, using a countable dense test family); its remaining function on K is invariant under the dense subgroup \(\rho(\Gamma)\), hence under K by strong continuity of translations in L². It is constant. The classical [Howe–Moore mixing theorem](https://doi.org/10.1016/0022-1236(79)90078-8) for a connected noncompact simple Lie group with finite center then implies that for any two L² functions their correlations tend to the product of integrals along every sequence tending to infinity in G. In particular this includes right geodesic-flow translations, with fiber-coordinate marks in local trivializations. This argument only establishes qualitative thickened correlation mixing for the fixed representation and requires no uniform gap. It is not yet a sharp double-coset counting theorem: extracting the perpendicular distribution still requires well-defined lifted stabilizer measures, thickening and boundary control. It is a serious additional anti-subsumption comparator, not an automatic new open pillar.

For the explicit near-trivial dense family (2), no uniform spectral gap in the base flat bundle exists even though each separate compact-extension G-action is mixing. A quantitative formulation must retain dependence on the representation and its relevant dynamical gap, and no unspecified global rate is imported here.

