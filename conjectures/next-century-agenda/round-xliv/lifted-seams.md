# Exact return-map obstruction for lifted reflection seams and nodal geodesics

## 1. The quantifier that matters

For a smooth embedded closed curve H in a compact Riemannian surface, let r_H be reflection of unit cotangent vectors based on H in the tangent line. A transverse nonzero return of z=(x,ξ) to H occurs at time T_j(z). The exact Toth–Zelditch condition (Definition 1 and equation (0.11) of [1104.4531v2, pp.3–4](https://arxiv.org/pdf/1104.4531v2)) excludes positive section-measure sets of equalities
$$ r_H G^{T_j(z)}z=G^{T_j(z)}r_H z. $$
Both returned covectors must lie over H. The reflected ray may have a *different return index* k at the same time; the paper explicitly allows j≠k. In particular first-return indices differing, different numbers of intermediate sheet crossings, and trivial global isometry group are not sufficient for asymmetry.

Throughout the arguments below the geodesic-flow section measure is positive on open sets of transverse initial data, and tangencies are excluded. For an embedded geodesic in negative curvature, distinct lifts in the universal cover are disjoint, and a transverse segment cannot hit the starting lift again.

## 2. Exact hyperbolic-geodesic criterion

**Theorem 1.** Let M=Γ\H² be closed orientable hyperbolic, H an embedded closed geodesic, A a lift of H, R reflection in A. Then positive-measure microlocal reflection symmetry of H is equivalent to
$$ (\Gamma\cap R\Gamma R)\setminus\operatorname{Stab}(A)\ne\varnothing. $$
Here reflection is the unique hyperbolic orientation-reversing isometry fixing A pointwise, not a presumed isometry of the quotient. The criterion is consistent with the reflected-subgroup mechanism in Toth–Zelditch Proposition 36 and Lemma 37.

*Proof.* If γ belongs to the set on the right, choose an open set of x in A and unit directions from x that reach γA transversely in finite positive time. Such directions exist since γA is distinct from A: join x to any point of γA; the resulting segment is transverse and transversality persists under small perturbations. The reflected ray reaches RγA=(RγR)A at exactly the same time. Project to the quotient. The endpoints are identified with the same y∈A by γ⁻¹ and (RγR)⁻¹; the latter composed with Rγ is R. The terminal tangent covectors are related by r_H, so the equality above holds. Both hits are transverse, and all data form an open section set. The index j may vary on this open set, but a countable union of null sets cannot contain it.

Conversely, at any transverse nonzero coincidence, the endpoints of the two lifted trajectories are γy and γ'y for y∈A (adjust by the axis stabilizer to choose the same lift of the footpoint). The first trajectory is reflected by R upstairs. Equality of reflected terminal covectors says that (γ')⁻¹Rγ fixes y and sends the returned unit vector to its reflection by R. The two orientation-reversing isometries agree at one point and on one unit tangent vector; their orientation-preserving quotient fixes this point and tangent and hence is the identity. Thus (γ')⁻¹Rγ=R, or γ'=RγR∈Γ. Because the nonzero transverse segment cannot return to A itself, γ does not stabilize A. This proves the criterion. □

The necessity argument requires the exact covector equality, not only equality of lengths of returning arcs. It would be wrong to infer full global reflection symmetry from the existence of one such return.

## 3. All finite covers of a reflection double fail asymmetry on the lifted seams

**Corollary 2.** If R normalizes Γ (the case of a seam in a reflection double), and K≤Γ is any finite-index subgroup, then the lifted seam corresponding to A in K\H² is microlocally symmetric.

Indeed RKR≤Γ is again finite index. Their intersection K∩RKR is finite index in Γ: the map to Γ/K×Γ/(RKR) on cosets gives the index bound ≤[Γ:K]². A finite-index subgroup of a cocompact surface group cannot stabilize A, since the stabilizer of a hyperbolic line in a torsion-free orientation-preserving discrete group is cyclic, whereas the finite cover has negative Euler characteristic. Theorem 1 applies even if R does not normalize K. Equivalently the common refinement given by K∩RKR itself admits the seam reflection; its returning symmetric pairs project to same-time pairs in the original cover.

In particular the nonnormal three-cover from Round XLIII has K equal to a point-stabilizer preimage in S₃. The intersection contains the simultaneous kernels of sheet monodromy and its reflected monodromy, of finite index at most 9 as above. It contains non-axis elements; for example one can choose a nonperipheral loop in a half and pass to a power in both kernels. The geometrically unequal halves D' and D₁ and the absence of global isometries do not matter.

The pulled-back odd Dirichlet eigenfunctions indeed vanish on the whole lifted seam. Under probability-volume normalization the normalized oldform is u∘p itself; under unnormalized volume the factor is 1/√3. On any arc its scalar evaluation at zero has W4 distance at least 1 from every unit-variance reference: W4 dominates W2 and the trace is identically zero. The pullback odd sector has Weyl density 1/6 of the full degree-three cover spectrum when counting dimensions. But the seam is **not admitted** by MEGA-macro, so the proposed attack is not a counterexample. This is exact, not a numerical test.

## 4. Stronger obstruction: *any* exact nodal closed geodesic on a hyperbolic surface is excluded

**Theorem 3.** On a closed orientable hyperbolic surface, an embedded closed geodesic on which a nonzero Laplace eigenfunction vanishes identically cannot satisfy Toth–Zelditch asymmetry. For a positive-frequency eigenfunction the same conclusion holds if its normal derivative vanishes identically there.

*Proof.* Lift the eigenfunction u to H². It is analytic by analytic elliptic regularity. The function u+u∘R has vanishing value and normal derivative on A in the Dirichlet case; in the Neumann case use u−u∘R. Analytic uniqueness (the equation in Fermi coordinates recursively determines every normal Taylor coefficient from the Cauchy data) gives u∘R=−u or +u on the whole plane.

Let L={g∈PSL₂(R):u∘g=u}. This is a closed subgroup containing Γ. If L is nondiscrete, its nonzero Lie algebra is invariant under Ad Γ. Borel density for a cocompact lattice in PSL₂(R) makes this subspace invariant under Ad PSL₂(R) (stabilizing a subspace is an algebraic condition); simplicity of sl₂ forces the entire Lie algebra, so L=PSL₂(R), and u is constant. This contradicts the nonzero Dirichlet data hypothesis or positive frequency in the Neumann case. Thus L is discrete. To see [L:Γ] finite, pick a point with trivial L stabilizer (avoid countably many elliptic fixed points); the L orbit meets a compact Γ fundamental set in finitely many points by proper discreteness. Every left coset Γg has a representative sending that point into the fundamental set, so only finitely many such cosets exist.

The parity identity implies RLR=L. Therefore both Γ and RΓR have finite index in L, their intersection finite index in Γ, and by Theorem 1 H is microlocally symmetric. □

This strengthens the specific cover test to every exact-geodesic nodal case on constant curvature −1. It does not assert a variable-curvature reflection principle along an arbitrary geodesic: the lifted global R need not exist for a general metric. It also does not prove a lower bound on *approximate* restriction masses or eliminate curved common nodal curves on all metrics.

## 5. Consequence for the repair

No curvature exclusion is forced by this test. Retain the exact all-return TZ condition and fixed macroscopic arc scale. Nonzero geodesic curvature a.e. is a sufficient asymmetry certificate on oriented hyperbolic surfaces by the direct argument in XLIII; it excludes totally geodesic reflection loci but is not a substitute for testing arbitrary variable-curvature metrics. Geodesics that are genuinely asymmetric remain legitimate probes. On integrable tori the recent [Wu–Xiao, 2610.23836](https://arxiv.org/abs/2610.23836) constructs nongeodesic common nodal curves, demonstrating why curvature alone is not a universal replacement of dynamical hypotheses; these integrable examples are outside the stated negative-curvature class.

Round XLIII's flat/tangent moving-arc counterexample remains valid on eligible curved H; only the false shrinking-arc quantifier stays withdrawn.
