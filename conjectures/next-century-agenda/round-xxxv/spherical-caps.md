# Spherical caps: exact local calibration, strict failure of frozen projections, and nonorientable scope

Let C_r⊂S^n be the round cap centered at o=e_(n+1), n≥2, 0<r<π/2. It is simple. Its boundary is b(ω)=(sin r ω,cos r), ω∈S^(n−1), and J(x)(ω)=d(x,b(ω)). We test the actual ACR axiom (n-volume control on all local nonexpanding Riemannian probes), not the stronger impossible demand of a 1-Lipschitz retraction.

## 1. Local linear calibration

For every interior x the boundary gradient u_x(b)=grad_x d(x,b) identifies the boundary with the unit tangent sphere at x (exit rays and simplicity). Let σ_x be pullback of normalized angular measure. Then T_x h=n∫u_x h dσ_x, T_x dJ_x=I, and |det T_x Q|≤1 for every linear Q:R^n→C(B) with rows of norm≤1. Indeed ∫u⊗u=I/n and the block covariance determinant bound of Round XXXIV applies, with equality forcing orthogonal composition. This also follows from infinitesimal.md and Bessel on the functions sqrt(n) u_i. It is a pointwise construction only, not a nonlinear P.

## 2. Exact failure of a fixed center first harmonic

Define the fixed first-harmonic statistic Λ(h)=−n∫ω h(ω)dσ and K=ΛJ. At o, grad d(o,b(ω))=−ω and dK_o=I. Thus K has a smooth local inverse near o. At any interior x, |Jac K|≤1 by the same covariance lemma using the fixed −ω in place of u_x. Equality requires the two fields to differ by one orthogonal transformation (equality in Cauchy–Schwarz and AM–GM), hence preserve antipodality.

Take x=(sin s e₁,cos s) for 0<s<r, and b(±e₂). Let c=cos s cos r. Their two gradients are (cx−b(±e₂))/sqrt(1−c²). Their sum equals 2 cos r(cos s x−o)/sqrt(1−c²)≠0. Thus at every sufficiently small nonzero s the differential of K is invertible with |Jac K|<1. If a retraction near this profile factors P=Q∘Λ, then PJ=id implies Q=K⁻¹ in a whole neighborhood of K(x). The isometric affine test F(v)(ω)=J(x)(ω)−ω·v satisfies ΛF=K(x)+v. Consequently its composition with P has Jacobian 1/|Jac K(x)|>1 at zero and in a neighborhood. This refutes the entire fixed center first-harmonic inverse scheme even arbitrarily close to o, not just this normalization or an exceptional point. It does not refute a moving-measure projection.

## 3. Exact failure of an ambient cosine/radial retraction formula

The identity cos d(x,b)=⟨x,b⟩ suggests a different candidate. Let A=∫bbᵀdσ=diag(sin²r/n I, cos²r), and define V(u)=A⁻¹∫cos u(b) b dσ. It has V(J(x))=x. When V≠0 set P(u)=V(u)/|V(u)|, followed by radial clamp into C_r wherever defined on the upper hemisphere. This is a true inverse on actual profiles but cannot satisfy RC.

Choose a constant c with r<c<π/2. Then V(c)=(cos c/cos r)o, hence P(c)=o, where clamp is inactive nearby. Use affine probe F(y)(ω)=c+ω·y, which is isometric with respect to the sup norm. The differential of V∘F in tangent directions at zero is −(sin c/sin r)I, by ∫ωωᵀ=I/n and ∫ω=0. Differentiating normalization gives

    d(PF)_0 = −tan c cot r I_n,
    |Jac(PF)_0|=(tan c/tan r)^n>1.

This strict inequality persists in an open neighborhood. It also blows up as c↑π/2 at fixed r. The most direct explicit spherical analog of a Lorentz-cone radial projection is therefore inadequate in every cap size, even before its undefined V=0 profiles are addressed.

## 4. Global nonexpansive retraction obstruction

For completeness the stronger metric version fails for all 0<r≤π/2, not because of degenerating conjugate points. Choose three equally spaced boundary points z_i on an azimuth great circle, Σω_i=0. Their common distance D=2 arcsin((sqrt3/2)sin r) has D/2<r. Choose D/2<L<r, and φ(b)=min_i[J(z_i)(b)+L]. Pairwise distance ≤D implies ||J(z_i)−φ||∞≤L. A nonexpanding P fixing J would produce y with d(y,z_i)≤L<r for all i, impossible because each ⟨y,z_i⟩>cos r but Σ z_i=3 cos r o, whose dot product with y is at most 3cos r. The same strict contradiction holds at the hemisphere. This extends the finite-radius simplex obstruction to positive curvature but is NOT a refutation of ACR's determinant-only test.

## 5. Conditional monotonicity of admissible radii

If C_R with R≤π/2 admits ACR then every concentric smaller C_r does. Set Eφ(b)=inf_(a∈∂C_r)[φ(a)+d_(C_R)(a,b)] for b∈∂C_R. It is 1-Lipschitz and maps actual profiles to profiles on C_R by the finite exit identity. The radial truncation Q(s,ω)=(min(s,r),ω) is nonexpanding since the spherical polar metric is ds²+sin²s dω² and sin is increasing on [0,π/2]. Outside C_r it has rank at most n−1. Therefore Q P_R E has the RC property (the composition derivative comparison of Round XXXIV applies even at the clamp interface). This monotonicity is not existence for any R. If ACR holds for all r<π/2 then the Gromov hemisphere inequality follows by volume limits without taking a limit of P_r.

## 6. Near-flat Burago–Ivanov audit

The classical 2010 [Annals theorem and actual PDF](https://annals.math.princeton.edu/2010/171-2/p10) proves strict orientable minimal filling and boundary rigidity for metrics sufficiently close to Euclidean. In particular small spherical caps after rescaling are in a near-flat regime. But the proof does not supply the actual ACR axiom on those caps: Proposition 6.6 constructs the projection using a competitor and extended collar; §7 integrates the first variation using Liouville invariance and Stokes; §8 tangent area comparison includes a nonzero first-variation term. Integrated cancellation is not a pointwise Jacobian inequality for every probe. Even though a min-plus extension from cap boundary distances to an appropriate set of directional distance functions is exact when their characteristics hit the boundary, it cannot remove this Stokes step. No full ACR retraction for a positive-curvature cap is claimed as a consequence of the published theorem. Near-flat strict filling is substantially weaker than the requested universal local Jacobian law.

## 7. Mod-two degree, Finsler and hemisphere scope

The quotient/filling rigidity lemma of Round XXXIV uses unsigned area, mod-two relative degree one and an equality derivative condition. Mod-two degree ensures surjectivity of the interior even for nonorientable N; with |Jac|≤1 and equal volumes, the area formula forces multiplicity one almost everywhere and orthogonal derivatives. Boundary identity and the small-ball volume argument imply an isometry, in particular orientability is then forced if the target is orientable. No oriented signed integral or Stokes on a nonorientable N is needed for this conditional deduction. The same argument applies through every dimension n≥2.

The hemisphere limit uses d_r(b(v),b(w))=arccos(cos²r+sin²r⟨v,w⟩)≤angular distance. Any Riemannian isometric filling of the round sphere's boundary, orientable or not, is thus a boundary-dominating competitor for every r<π/2. If the cap retractions exist, its volume is ≥Vol(C_r), so on taking the limit it is at least half the unit sphere's volume. This does not require the hemisphere itself to be simple.

The literature requires exact topological distinctions. Pu gives disk filling of the round equator; Ivanov [0910.2257](https://arxiv.org/abs/0910.2257) proves minimality among disks for simple two-dimensional metrics, not all topologies. [Bangert–Croke–Ivanov–Katz math/0405583](https://arxiv.org/abs/math/0405583) establishes orientable genus-one and certain hyperelliptic cases. [Cossarini 2009.02415](https://arxiv.org/abs/2009.02415), Main Theorem 1.2, proves the sharp Holmes–Thompson bound for self-reverse Finsler Möbius-band fillings, hence Riemannian Möbius bands. General nonorientable fillings are not settled by these. [Züst 2104.04498](https://arxiv.org/abs/2104.04498) gives an almost calibration in the injective hull and oriented near-hemisphere estimates rather than arbitrary global optimality. [Chen–Li–Zhong 2609.08251](https://arxiv.org/abs/2609.08251) derive 14ζ(3)/π≈5.35677 for arbitrary orientability via odd Fourier coefficients; the newer [Elliott signed-coarea preprint](https://hexagonmath.org/pdf/2611.01488v1) (Hexagon, indexed [aiXiv 2612.00049](https://aixiv.online/abs/2612.00049), not arXiv 2611.01488 which is unrelated) reports a finite-certificate bound 6.130958 still below 2π. Its proof is not an input here. In higher dimensions the classical orientable comparison topology can often be reduced to topological disks via Gromov's filling-volume argument; it does not prove optimal hemisphere volume. No verified Riemannian nonorientable or arbitrary high-genus smaller-volume hemisphere filling was located in this audit.

The reversible Finsler countermodels of Round XXXIV have nonquadratic tangent norms and compare Holmes–Thompson volume. They cannot be fed directly to the Riemannian RC test. Even a Finsler probe whose directional unit speeds obey the coordinate constraints generally does not have the Euclidean AM–GM equality characterization for Riemannian tangent Jacobians. This is why the stronger Finsler-isometry conclusion is not implied. We do not assume any unproved equivalence between Holmes–Thompson and inscribed Riemannian filling areas.

**Verdict:** the positive-curvature global ACR question is genuinely open in this analysis; the fixed first-harmonic and cosine-radial candidates are rigorously false, while the pointwise optimal maps are correct. Neither the hemisphere limit nor the stronger nonexpansion wall is a demonstrated refutation of ACR. No forced small-cap calibration claimed from an integrated filling theorem.


## 8. An unconditional full retraction with quantitative overbudget for small caps

Although we cannot certify the exact budget one on any nonzero cap, we can construct retractions on the entire C(B) with an explicit budget converging to one as r→0. This is stronger than pointwise tangent calibration. Use the Round XXXIV distortion d_cal (no rigid equality claim for a budget>1).

Here is a general finite-dimensional construction. Let L:C_r→D⊂R^n be a smooth radial diffeomorphism to a closed Euclidean ball, with Lipschitz constant K and an inverse whose Riemannian absolute n-Jacobian is at most B. For each v∈S^(n−1) extend v·L(x) from the geometric sheet by

    l_v(u)=inf_{x∈C_r}[v·L(x)+K||u−J(x)||∞].

Because J is distance-preserving and L is K-Lipschitz, l_v(J(x))=v·L(x). The extension is K-Lipschitz in u and continuous in v. Define Q(u)=n∫v l_v(u)dσ and clamp by nearest Euclidean projection to D. This fixes L(x) on the sheet. Lemma A of Round XXXIV with scalar gradient bound K yields |Jac(QF)|≤K^n for arbitrary nonexpanding n-probes F, and clamping cannot increase this budget. Composing with L⁻¹ gives a globally defined locally Lipschitz retraction with budget BK^n.

Two exact choices of L in spherical polar coordinates give:

* Orthographic radius ρ(s)=sin s: radial singular value cos s, angular singular values 1, so K=1. The inverse Jacobian is 1/cos s≤sec r. Thus d_cal(C_r)≤sec r.
* Chord radius ρ(s)=2sin(s/2): radial singular value cos(s/2), angular singular values sec(s/2), so K=sec(r/2). The inverse determinant is cos(s/2)^(n−2)≤1 for n≥2. Thus d_cal(C_r)≤sec^n(r/2).

The polar formulas extend smoothly across the center; local derivative bounds give global Lipschitz bounds for the length metric on the convex cap. We have proved the unconditional quantitative statement

    1 ≤ d_cal(C_r) ≤ min(sec r, sec^n(r/2)).

In particular the budget is at most 1+min(1/2,n/8) r²+O_n(r⁴). There is no asserted equality budget or sharpness of the upper bound. This construction avoids the frozen-center inverse failure by allowing distance-based Lipschitz extensions from the entire embedded sheet, rather than inverting a single linear moment of the observed profile. It also avoids incorrectly upgrading the integrated near-flat minimality theorem to a pointwise budget-one retraction.
