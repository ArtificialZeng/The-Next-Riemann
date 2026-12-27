# Marked length domination: the optimal action-space dilation

This is an unconditional sharp infimum theorem for continuous Busemann probes, followed by a conditional volume comparison using ACR. We distinguish the infimum from attainment at the critical constant.

## 1. Setup and theorem

Let X and Y be complete simply connected pinched negatively curved Riemannian n-manifolds, n≥2, with a common torsion-free group Γ acting freely, properly and cocompactly by isometries. A marking identifies the two groups; the dimensions need not agree for the metric theorem alone. Write o in X, y0 in Y for arbitrary basepoints. Let B=∂∞X and b_ξ(x) be the X-Busemann function normalized by b_ξ(o)=0, with the sign convention of Round XXXIV. The affine isometric action on C(B) is

    T_g u(ξ)=u(g⁻¹ξ)+b_ξ(go).

Write ℓ_X(g), ℓ_Y(g) for the common stable displacement and closed-geodesic lengths, and set

    L = sup_(g≠1) ℓ_X(g)/ℓ_Y(g).

The lengths of nonidentity elements are positive. By the Švarc–Milnor lemma the two orbit metrics are quasi-isometric; apply the coarse inequalities to powers and divide by the power to obtain 0<L<∞.

**Theorem.** The infimum of Lipschitz constants of all Γ-equivariant maps Y→C(B), using the ordinary uniform norm, is exactly L. For every λ>L the formula

    F_λ(y)(ξ) = inf_(g∈Γ) [ b_ξ(go) + λ d_Y(y,gy0) ]             (1)

defines a continuous-valued equivariant λ-Lipschitz probe. At λ=L it still gives an equivariant L-Lipschitz probe into the bounded-function Banach space ℓ∞(B), but continuity in ξ is not automatic. We do not assert C(B)-valued attainment at L.

In particular, if all marked lengths in Y dominate their X counterparts, a continuous-valued probe exists with Lipschitz constant 1+ε for every ε>0. If L<1 there is a nonexpanding continuous-valued probe. The case L=1 requires the distinction between an infimum and its attainment.

## 2. Uniform closing with a finite correction set

We give the elementary closing lemma needed to recover the exact optimal multiplicative constant, not merely a bound with a larger multiplier.

Use a hyperbolicity constant δ for which the Gromov product satisfies

    (x|z)_w ≥ min((x|y)_w,(y|z)_w) − δ.

The deck action on X is non-elementary: the compact quotient has dimension at least two and strictly negative curvature. Choose two axial elements h1,h2 with disjoint endpoint sets; such elements exist for a non-elementary cocompact hyperbolic action. Let H={1,h1,h2}. For each pair of boundary points ξ,η, not necessarily distinct, at least one h∈H has ξ≠h⁻¹η. Indeed, if equality held for every h, the identity would first force ξ=η and then both h1,h2 would fix ξ. This contradicts disjoint endpoint sets.

There is a uniform A<∞ such that for every g∈Γ, one can choose h∈H with

    (gh o | (gh)⁻¹o)_o ≤ A.                                    (2)

Otherwise choose g_i for which the minimum of these three products tends to infinity. Their displacements tend to infinity. Properness and compactness of the visual compactification of X allow a subsequence with g_i o→ξ and g_i⁻¹o→η on its boundary. For each fixed h, the distance between g_i h o and g_i o is the constant d_X(ho,o), so g_i h o→ξ; and (g_i h)⁻¹o=h⁻¹ g_i⁻¹o→h⁻¹η. Divergent Gromov products force these two boundary limits to coincide (the product topology of the hyperbolic compactification). Thus ξ=h⁻¹η for all three h, impossible. This proves (2), including bounded-displacement elements.

For completeness, (2) gives a uniform estimate on the stable length of k=gh. Let x_j=k^j o, D=d_X(o,ko). Every turn product (x_(j−1)|x_(j+1))_(x_j) is at most A. If D>2A+2δ, induction shows

    (x_0|x_(j+1))_(x_j) ≤ A+δ,    j≥1.

For j=1 this follows from the turn bound. Given the bound at j−1, the identity for products on the segment x_(j−1),x_j implies (x_0|x_(j−1))_(x_j) ≥ D−A−δ>A+δ. If also (x_0|x_(j+1))_(x_j)>A+δ, the displayed hyperbolicity inequality contradicts the turn bound at j. This closes the induction. Hence

    d_X(x_0,x_n) ≥ nD−2(n−1)(A+δ),

and dividing by n gives ℓ_X(k)≥D−2A−2δ. If D≤2A+2δ, the same lower bound is trivial because stable length is nonnegative.

Now choose h as in (2), using the finite set H alone. Put C_X=max_(h∈H)d_X(o,ho), C_Y=max_(h∈H)d_Y(y0,hy0). Triangle inequalities, the definition of L, and the stable length upper bound by one displacement imply

    d_X(o,go)
      ≤ C_X + d_X(o,gh o)
      ≤ C_X + 2A + 2δ + ℓ_X(gh)
      ≤ C_X + 2A + 2δ + L ℓ_Y(gh)
      ≤ L d_Y(y0,gy0) + C_X + 2A + 2δ + L C_Y.

The length comparison also holds when gh is the identity, since both stable lengths are then zero. We have proved the uniform additive estimate

    d_X(o,go) ≤ L d_Y(y0,gy0)+C.                               (3)

This is the standard finite-correction closing mechanism and is consistent with the established relation between marked dilations and optimal coarse orbit maps. The argument uses no new rigidity hypothesis.

## 3. Continuous probes above the critical constant

The Busemann inequality gives |b_ξ(go)|≤d_X(o,go). Thus by (3) the terms in (1) are bounded below by

    (λ−L)d_Y(y0,gy0)−C−λ d_Y(y,y0).

The term g=1 provides an upper bound λd_Y(y,y0). If λ>L, then for y in any bounded set only finitely many g can attain or approach the infimum, uniformly in ξ. Indeed, the lower bound grows without limit as the orbit displacement tends to infinity, and the proper action has finitely many orbit points in bounded balls. The infimum is consequently a locally finite minimum of continuous functions. It is jointly continuous in (y,ξ). Compactness of B gives continuity as a map into C(B). Each scalar term is λ-Lipschitz in y, so their infimum is λ-Lipschitz in the uniform norm.

The Busemann basepoint-change identity is

    b_ξ(hgo)=b_(h⁻¹ξ)(go)+b_ξ(ho).

Substitute g=hk into (1), and use the isometric action on Y, to obtain

    F_λ(hy)(ξ)=F_λ(y)(h⁻¹ξ)+b_ξ(ho).

This is the required affine equivariance.

Conversely, let F be any equivariant map with Lipschitz constant λ and let ξ=g⁺ be the attracting endpoint of a nonidentity element. It is fixed by g. At this endpoint the Busemann displacement b_ξ(g^m o) equals −mℓ_X(g), because basepoint changes cancel at fixed endpoints and the value can be computed on the axis. Equivariance therefore gives

    m ℓ_X(g)
      = |F(g^m y)(ξ)−F(y)(ξ)|
      ≤ λ d_Y(y,g^m y).

Divide by m and let m→∞. It follows that λ≥L. Combined with (1), this proves the exact infimum theorem.

## 4. Critical attainment: the remaining gap

At λ=L, the same bound in §3 is finite and uniform in ξ, but no longer grows with g. Formula (1) is still a real bounded function for each y and all equivariance and uniform Lipschitz estimates remain valid. An infimum of infinitely many continuous functions, however, need not be continuous.

Here is an exact geometric calibration of that danger, independent of ACR. Let X=Y be the Cayley tree of F(a,b), with all edges length one. Put target basepoint o=a and source basepoint y0=1, so L=1. Use b_ξ^1 for the Busemann function normalized at the identity. At y0, the critical formula becomes

    E(ξ)= inf_g [b_ξ^1(ga)+|g|]−b_ξ^1(a).

For ξ=b^∞, the tree formula b_ξ^1(w)=|w|−2|w∧ξ| shows the infimum is 1: if appending a does not cancel the last letter of g then |ga|=|g|+1 and the common prefix with b^∞ has length at most |g|; if it cancels then |ga|=|g|−1 and the common prefix has length at most |ga|. In either case the term is at least 1, with equality at g=1. Since b_ξ^1(a)=1, E(ξ)=0.

For ξ_i=b^i a b^∞, i≥1, take g=b^i. Now ga is a prefix of ξ_i; the term before subtracting b_ξ_i^1(a) is −1, the absolute lower bound from the Busemann triangle inequality. Again b_ξ_i^1(a)=1, hence E(ξ_i)=−2. The ξ_i converge to ξ, and E is discontinuous. Actual continuous-valued equivariant isometric probes do exist here (the original Busemann embedding). This is a counterexample to the naive critical-envelope argument, not to existence of another exact critical probe.

The same discontinuity in fact occurs in the smooth class of the theorem. Let X=Y be the universal cover of a closed hyperbolic surface, e a point on a lifted simple closed geodesic, and ξ0 its forward endpoint. Choose a point a at distance d>0 from e whose initial unit tangent v_a differs from this geodesic's forward tangent v0 at e. Use target basepoint a and source basepoint e. For the critical formula at e, put

    E(ξ) = inf_g [b^e_ξ(ga)+d_X(e,ge)] − b^e_ξ(a).

The Busemann inequality gives E(ξ)≥−d−b^e_ξ(a) for every ξ. We first show this inequality is strict at ξ0. If the infimum attained the lower bound (whether or not it is achieved by a group element), there would be g_i for which the two nonnegative deficiencies

    A_i = d_X(e,g_i e)+b^e_(ξ0)(g_i e),
    B_i = b^e_(ξ0)(g_i a)−b^e_(ξ0)(g_i e)+d

both tend to zero. The first condition forces g_i e to approach the forward ray e→ξ0. To verify this explicitly, place e=(0,1) and ξ0=∞ in the upper-half-plane model. Then b^e_(ξ0)(x,y)=−log y and cosh d_X(e,(x,y))=(x²+y²+1)/(2y). For a divergent subsequence with A_i→0, necessarily y_i→∞; dividing this identity by y_i yields (x_i/y_i)²→0. Its distance to the vertical ray is then arcsinh(|x_i|/y_i)→0, as its perpendicular foot has height at least 1 eventually. A bounded subsequence instead converges to a ray point, since equality d_X(e,z)+b^e_(ξ0)(z)=0 characterizes that forward ray.

The projected tangent vectors at g_i e toward ξ0 thus approach the forward periodic orbit in the unit tangent bundle of the quotient. In constant curvature the unit vector field toward a fixed ideal endpoint is smooth with uniformly bounded covariant derivative (its Busemann Hessian has norm at most one), so tangent closeness follows from basepoint closeness to the ray. Meanwhile Busemann covariance gives

    B_i = b^e_(g_i⁻¹ξ0)(a)+d,

and equality b^e_ζ(a)=−d characterizes exactly the ideal endpoint of the ray from e through a. Compactness of the boundary and B_i→0 therefore force the corresponding unit tangent vectors, translated back by g_i⁻¹, to approach v_a. Their projections all have basepoint the projection of e. The simple closed geodesic has only its forward tangent v0 over this point on its forward periodic orbit. Consequently v_a=v0, contrary to choice. Thus E(ξ0)>−d−b^e_(ξ0)(a).

On the other hand, equality E(ξ)=−d−b^e_ξ(a) holds whenever the forward ray from e to ξ projects to a forward-dense orbit of the geodesic flow on the quotient. Indeed choose times tending to infinity when its projected tangent tends to v_a. Lift these near-visits to the orbit points g_i e. The distance from g_i e to the ray tends to zero, so A_i→0 for this ξ by the two Lipschitz inequalities. The tangent convergence and the same covariance argument give B_i→0. This attains the lower infimum bound. Such endpoints are dense in B: the compact hyperbolic geodesic flow has a forward-dense orbit (e.g. by Liouville ergodicity and full support), its lift's forward endpoint gives a forward-dense ray from any basepoint by time-shifted asymptoticity, and all Γ translates retain that property. Minimality of the cocompact group's boundary action makes those translates dense. Taking such endpoints tending to ξ0 and using continuity of b^e_ξ(a) proves discontinuity of E at ξ0.

Even in this smooth example J_X is an exact continuous-valued nonexpanding equivariant probe, since X and Y are identical as metric spaces. The obstruction concerns the specific critical-envelope formula, not existence of another exact probe.

For clarity, the following orbit condition is necessary for exact C(B)-valued attainment: some f∈C(B) obeys

    ||T_g f−f||_∞ ≤ L d_Y(y0,gy0)    for every g.                 (4)

It is sufficient for the corresponding orbit map and for its bounded-function extension by coordinatewise McShane. It is not automatically sufficient for a continuous-valued extension. Indeed C(B) is not generally an injective metric space. For example on B=[0,1], take distinct points x_i→0 and continuous functions f_i with mutually disjoint supports, f_i(x_i)=2(−1)^i, and uniform norms 2. They are pairwise at distance at most 2. A metric star with leaves at pairwise distance 2 and center at distance 1 from each leaf admits this 1-Lipschitz leaf map, but a continuous-valued 1-Lipschitz extension to its center would be forced to take alternating signs of absolute value at least one at x_i, impossible.

A precise compactness criterion is available. Suppose a sequence of equivariant continuous-valued probes has Lipschitz constants tending to L and, over one compact source fundamental set, uniformly bounded values with a common modulus of continuity in ξ. The Lipschitz bounds in y give joint equicontinuity. Arzelà–Ascoli on the compact product yields a uniformly convergent subsequence there; equivariance extends the limit consistently to Y. The limit is an equivariant L-Lipschitz C(B)-valued probe. Conversely an exact probe supplies a constant sequence satisfying that criterion. The present proof of (1) provides uniform bounds on compact source sets but not the required boundary modulus.

When all length ratios are exactly L, rescale Y by L, and the length-equality argument of Round XXXIV, reductions.md §3, identifies the two affine cocycles by a continuous coboundary. The translated rescaled-Y Busemann embedding is then an exact critical probe. We do not deduce general (possibly nonconstant ratio) critical attainment from this equality case.

A positive Livšic subaction for the geodesic flow gives a one-sided inequality along parametrized geodesics, on a space that remembers both ideal endpoints (and a time parameter). To obtain a C(B)-valued critical probe one additionally needs compatible continuous dependence on the forward endpoint and the global Lipschitz inequality between arbitrary basepoints. The flow subaction theorem alone is not that extension theorem. No proof or counterexample to general smooth critical attainment is claimed here.

## 5. Quantitative volume consequence

Return to equal dimensions n, and let d_cal(X) be the retraction budget of Round XXXIV: the infimum of d(P) over equivariant locally Lipschitz retractions P:C(B)→X, where d(P) bounds the essential absolute n-Jacobian of compositions of P with every local nonexpanding Riemannian n-probe.

For any λ>L and any such retraction of finite budget, regard Y as equipped with the scaled Riemannian length metric λd_Y, or equivalently the tensor λ²g_Y. Formula (1) is a nonexpanding probe on this metric. Thus the equivariant composition P F_λ, which descends to the compact quotients, has

    |Jac_(g_Y,g_X)(P F_λ)| ≤ λ^n d(P)    almost everywhere.

The quotient map is locally Lipschitz and induces the specified marking of fundamental groups. Both quotients are aspherical and the marking is an isomorphism; consequently the map is a homotopy equivalence by Whitehead, and has mod-two degree one (or absolute oriented degree one if oriented). The area formula and surjectivity give

    Vol(X/Γ) ≤ ∫_(Y/Γ) |Jac(P F_λ)| ≤ d(P) λ^n Vol(Y/Γ).

First take λ↓L, then infimize over P. This proves the exact quantitative comparison

    Vol(X/Γ) ≤ d_cal(X) L^n Vol(Y/Γ).                          (5)

It is vacuous if d_cal(X)=∞; it does not assume ACR and does not require a minimizing retraction or an exact critical probe. Under ACR, d_cal(X)=1, and (5) implies the Croke-type marked volume inequality whenever every marked length in Y is at least its counterpart in X.

If an exact L-Lipschitz C(B)-valued critical probe exists and X admits an ACR retraction realizing the rigid budget 1, equality Vol(X/Γ)=L^n Vol(Y/Γ) makes the composition's Jacobian equal to one almost everywhere for the scaled metric. The rigid equality clause forces an infinitesimal isometry. The degree-one volume-rigidity lemma of Round XXXIV, reductions.md §1, now gives a marked isometry between X/Γ and (Y/Γ, L²g_Y). In particular, when L=1 it is a marked isometry with the original metric. Neither equality in (5) with arbitrary budget d_cal(X)>1 nor equality obtained only as a limit of approximate probes justifies this rigidity conclusion.

## 6. Literature firewall and scope

* Croke and Dairbekov, [Lengths and volumes in Riemannian manifolds](https://doi.org/10.1215/S0012-7094-04-12511-4), Duke Math. J. (2004), prove marked length domination implies area domination and equality rigidity for negatively curved closed surfaces. Formula (5) is a conditional higher-dimensional statement with an explicit retraction distortion factor, not a new proof of their surface result.
* Cantrell and Reyes, [Approximate marked length spectrum rigidity in coarse geometry](https://arxiv.org/abs/2410.01965), JLMS 113 (2026), establish the relation between marked dilations and optimal multiplicative constants in the coarse-geometric setting and quantify approximation by short classes. The finite closing step is classical; the present construction explicitly converts its additive remainder into continuous affine Busemann probes at every strict constant.
* Constantine, Lafont and Thompson, [Sub-actions for geodesic flows on locally CAT(-1) spaces](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/subactions-for-geodesic-flows-on-locally-cat1-spaces/442E4A4792A9BB2E1EBE108F191216FD), prove a positive Livšic theorem and extend marked-volume rigidity methods to certain buildings and surface amalgams. The subaction theorem does not, as stated, furnish the endpoint-continuous nonexpanding extension required here.
* [Marked length spectrum and area of surfaces with Anosov geodesic flow](https://arxiv.org/abs/2610.32489), October 2026 preprint, extends the surface area comparison to reversible Finsler metrics with Anosov reference geodesic flow. It does not establish higher-dimensional ACR.
* Guillarmou and Lefeuvre, [The marked length spectrum of Anosov manifolds](https://annals.math.princeton.edu/2019/190-1/p06), prove local marked-length rigidity for appropriate metrics in higher dimension and local volume rigidity. The present comparison is global but conditional on the retraction budget.

The closed non-elementary setting is essential in the proof as written. We make no claim about parabolic elements, cusps, arbitrary noncocompact actions, or nonnegative-curvature manifolds. The main new interface is an exact infimum theorem for affine action probes and its quantitative ACR consequence. It is not a proof of the ACR hypothesis or general critical attainment.

## 7. Exact critical measurable probes in the symmetric calibration

The ideal exponential projections in rank-one-calibration.md are defined by integrals against visual measure. For those symmetric targets the construction extends to bounded Borel profiles under the same affine action, with sup-norm probes, and the coercivity, differentiation and Jacobian/equality proof still applies. The profile derivatives are scalar; no Banach-valued differential or continuity in ξ is used. The critical envelope (1) is jointly Borel because it is a countable infimum of continuous real functions, bounded on compact source sets, and Lipschitz in the source uniformly over ξ. Thus it can be composed at λ=L with the calibrated symmetric projection even when the envelope itself is discontinuous in ξ. On each compact subset of Y the objective's positive weights are uniformly bounded above and below, the minimizing point lies in a fixed bounded set by coercivity, and the uniformly positive Hessian there makes the composition locally Lipschitz. Fubini with the visual measure and the same covariance estimate prove the rigid Jacobian bound. Equivariance holds by the visual conformal identity. Consequently for a symmetric rank-one target there is an exact degree-one quotient comparison with volume bound Vol(X/Γ)≤L^n Vol(Y/Γ), equality implying isometry to the scaled Y. In settings of Besson–Courtois–Gallot entropy rigidity (and the corresponding Cayley result), this recovers an existing consequence: counting marked periods gives h(Y)≤h(X) under domination, and entropy-volume rigidity then gives the volume bound. Here the proof instead uses a critical action probe and the explicit projection.

This exact measurable construction does NOT close the general C(B) critical attainment gap. Without a proved extension of an arbitrary ACR retraction to bounded Borel action functions satisfying the same inequality, applying P to the discontinuous envelope would be ill-typed.

## 8. Quantitative near-equality compared to the 2025 baseline

If both targets satisfy ACR and 1−ε≤ℓ_Y/ℓ_X≤1+ε for every nontrivial marking, the two applications of (5) imply the explicit volume sandwich

    (1−ε)^n ≤ Vol(Y/Γ)/Vol(X/Γ) ≤ (1+ε)^n.

More generally the lower bound is (1−ε)^n/d_cal(X) and the upper bound d_cal(Y)(1+ε)^n. This is a dimension-only multiplicative volume conclusion from the hypothesized budgets, not by itself a bi-Lipschitz estimate on a particular map. Karen Butt's [Geometry & Topology 29 (2025), 3995–4054](https://msp.org/gt/2025/29-8/gt-v29-n8-p02-p.pdf), Theorem C, establishes quantitative volume closeness under specified geometric hypotheses; Theorem B and companion surface results obtain much stronger derivative control with the locally symmetric reference restrictions and dynamical bounds. The proof uses a controlled conjugacy of geodesic flows, regularity of stable/unstable foliations and BCG differential estimates. Our conditional sandwich does not replace those unconditional stability results, and cannot produce derivative closeness without a quantitative equality-stability theorem for rigid calibrations. In particular approximate critical probes alone give no general compactness of the resulting maps.
