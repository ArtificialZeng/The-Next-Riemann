# Qualitative microlocal asymmetry does not imply shrinking-arc equidistribution

## Fixed analytic circle and positive-density countersequence

Let D be a compact orientable hyperbolic surface with one geodesic boundary C (genus at least two), and M its smooth double. Reflection σ across C is an isometry. Choose an orthonormal eigenbasis of the odd sector, normalized in L²(M,dvol), with −Δu_j=λ_j²u_j and u_j∘σ=−u_j. Every u_j vanishes identically on C. Odd eigenfunctions are precisely odd extensions of Dirichlet eigenfunctions on D, after normalization; their counting function has half the full Weyl density. Choose a sufficiently small embedded distance circle H tangent to C at p. It satisfies the exact Toth–Zelditch microlocal asymmetry condition (Corollary 1, §10.1 and Lemma 35 of https://arxiv.org/pdf/1104.4531); the direct geometric lemma below also proves this. In signed Fermi coordinates around C, the height of H over C satisfies |r(s)|≤C_0 s² for H-arclength s centered at p.

For every normalized odd eigenfunction, the usual local eigenfunction bound ||∇u_j||∞≤C λ_j^{3/2} (spectral cluster estimate in dimension two) gives

    |u_j(H(s))|≤C λ_j^{3/2}s².

Thus the normalized trace average over |s|≤ℓ_j=λ_j^{-α} tends to zero for 3/4<α<1, although λ_jℓ_j→∞. This is inconsistent with the positive trace density 1/Vol(M).

A stronger positive-density version holds for every 1/2<α<1. The derivative local Weyl bound for a dyadic spectral band is

    Σ_{Λ≤λ_j<2Λ, odd}|∇u_j(z)|² ≤ C Λ⁴,

uniformly in z. By Cauchy–Schwarz on the normal segment from C to H(s), the left side with |u_j(H(s))|² instead is bounded by C Λ⁴ s⁴. Since all ℓ_j in this band lie between (2Λ)^{-α} and Λ^{-α}, we have

    Σ_band (2ℓ_j)^{-1} ∫_{-ℓ_j}^{ℓ_j}|u_j(H(s))|²ds ≤ C Λ^{4−4α}.

Divide by N_odd(Λ,2Λ)~c Λ²: the mean is O(Λ^{2−4α})→0. For α>1/2, Markov at threshold Λ^{1−2α} gives a vanishing bad proportion in each dyadic band, hence in all cumulative counts. The good subsequence has relative density one in the odd sector. The ordinary bulk QE theorem and the fixed-curve QER theorem apply to the full parity-adapted eigenbasis and yield density-one full sequences. Their intersection with the above good odd subsequence has relative density one in the odd sector. Therefore the countersequence can simultaneously be bulk QE and fixed-H QER. This is not a failure of either classical theorem, which is not uniform over shrinking test supports. The same proof for contact order k (|r(s)|≤C|s|^k) gives density-one failure when α>1/k.

## A direct asymmetry lemma for smooth curved marks

**Lemma.** Let M=Γ\\H² be an orientable closed hyperbolic surface, and H a smooth embedded closed curve whose geodesic curvature is nonzero at arclength-almost every point. Then H satisfies the exact zero-measure microlocal-reflection-symmetry condition of Toth–Zelditch Definition 1 (arXiv:1104.4531v2, equation (0.11)).

Proof. Fix a starting point x∈H and lift it to the universal cover. Let R_x be the orientation-reversing hyperbolic reflection through the tangent geodesic of the lifted H at x. It fixes x, and its derivative is exactly covector reflection r_H. If a direction v has a nonzero return time t for which r_H G_t(x,v)=G_t r_H(x,v), the two geodesics return to the same point modulo Γ at the same time. In the cover their endpoints are z and R_x z; consequently R_x z=γz for some γ∈Γ. The point z is in both a lift of H and the fixed set of γ^{-1}R_x. The latter is empty or a hyperbolic geodesic, since an orientation-reversing isometry with a fixed point is a reflection. Any lift of H meets a geodesic in a set of arclength measure zero: otherwise at almost every density point of the intersection its local signed distance to the geodesic and its first two derivatives vanish, forcing zero geodesic curvature. (The second derivative vanishes by the Taylor expansion at an accumulation point of zeros with zero first derivative.) There are countably many γ and lifts of H. Radial projection from x to the initial direction is locally Lipschitz away from x, and z≠x because t≠0 in H². Thus the set of possible initial directions has one-dimensional measure zero for each x; the same reasoning works for backward returns. Fubini gives zero microlocal Liouville measure. QED.

This argument uses the exact same-time condition, not a purported equivalence to merely observing coincident endpoints at unequal times. It gives a direct extension of the distance-circle example in Toth–Zelditch §10.1 to smooth curves with nonzero curvature almost everywhere, even with arbitrarily flat isolated tangency. It does not claim that every smooth curve is asymmetric.

## Flat tangency defeats any prescribed shrinking scale

In Fermi coordinates about a geodesic seam C, g=dr²+cosh²(r)ds². The numerator determining the sign of the curvature of the graph r=f(s) is

    K_f=f''−sinh(f)cosh(f)−2tanh(f)(f')².

For f(s)=exp(−1/s²) (f(0)=0), this is positive for sufficiently small |s|>0, since f''/f=4/s⁶−6/s⁴. Replace the bottom arc of a sufficiently small tangent distance circle by this graph near p. A smooth cutoff, real analytic in the transition intervals, gives an embedded closed smooth H. The curvature is nonzero almost everywhere: it is positive on the inner piece except at p, nonzero on the circular piece, and real analytic and not identically zero on each transition interval (its endpoint limit equals nonzero circular curvature). Hence the lemma applies. For ℓ=(A log λ)^{-1/2}, A>3/2, the trace average tends to zero for every odd eigenfunction, by the sup derivative bound. Changing arclength versus Fermi coordinate causes no difficulty: |s_Fermi|≤|s_arclength| since the graph metric dominates ds². Thus the argument defeats logarithmic mesoscopic scales, rather than only polynomial scales.

In fact any prescribed positive shrinking scale ℓ(λ)→0 can be defeated by choosing a fixed smooth mark adapted to that scale. Fix A>3/2 and for small s>0 set β(s)=inf{λ^{-A}: λ≥1, ℓ(λ)≥s}, with an empty infimum replaced by 1. This is positive and nondecreasing because ℓ→0. Choose a nonnegative smooth nondecreasing function φ with φ(t)=0 for t≤0, φ(t)=1 for t≥1. For n≥1 choose 0<a_n≤2^{-n²−n} min(1,β(2^{-n})), and let

    g(s)=Σ_{n≥1} a_n φ(2^n s−1),  s≥0.

This is smooth, positive for s>0, nondecreasing, at most 1, flat at 0, and g(s)≤β(s) (a term can be nonzero only if 2^{-n}<s). Indeed all differentiated series are uniformly absolutely convergent and derivatives vanish to all orders at 0 because only large n contribute there. Let f(s)=∫_0^{|s|} (|s|−u)g(u)du. Then f is smooth and even, f''=g(|s|), f≤s²g/2, |f'|≤|s|g, and K_f≥g(1−Cs²)>0 for small nonzero s. At |s|≤ℓ(λ) we have f(s)≤ℓ²λ^{-A}. Every odd eigenfunction satisfies sup |u|≤Cλ^{3/2−A}ℓ²→0 on the corresponding centered arc.

For completeness, patch this more general inner graph to a tangent circle without assuming the transition is analytic. The initial cutoff interpolation is already of nonzero curvature near both transition endpoints. On a compact core containing all possible zeros, select a smooth perturbation ψ(s)=(s−c)² and cut it off in endpoint regions where curvature is bounded away from zero. By choosing small patch size and small perturbation ε, the derivative of K_{f+εψ} with respect to ε on the core is

    ψ''−(cosh²r+sinh²r+2 sech²r (r')²)ψ−4 tanh r r'ψ' >1,

where r=f+εψ denotes the interpolated graph. This follows from bounded slopes, ψ''=2, |ψ|=O(b²), |ψ'|=O(b) on a patch of width O(b). The cutoff interpolation of the small graphs can be made with bounded slopes. In the remaining cutoff regions curvature stays away from zero for all sufficiently small ε. For each fixed core s at most one ε yields zero curvature; by Fubini almost every sufficiently small ε gives zero arclength measure of such s. Apply independently on both transitions. The resulting fixed embedded H has asymmetry by the lemma and retains the exact inner flat graph. No λ-dependent curve is required.

## Removing the global seam reflection

The counterexample does not require the ambient manifold possessing a global reflection across the lifted nodal geodesic. Let M be the double above and give its fundamental group the usual doubled presentation with generators a_i,b_i in each half. Map it onto S_3 by a_1↦(12), a_2↦(123) in the first half, all remaining generators (including all generators in the second half) to identity. The boundary words map to identity, so the amalgam relation holds. The inverse image K of the stabilizer of one of three letters defines a connected three-sheeted cover p:M'→M. The deck group N(K)/K is trivial, as the stabilizer is self-normalizing in S_3. The reflection σ exchanges the two halves; σ_*K is not conjugate to K: K and every conjugate contain the kernel of the quotient map, in particular the second-half subgroup, while σ_*K does not contain every second-half generator. The reflection thus does not lift.

Each seam component lifts with degree one because its boundary word has trivial quotient image. If an isometry of M' fixed one such lifted seam pointwise and reversed its normal, p∘ι and σ∘p would be local isometries with the same germ near that seam point (value and differential determine a local isometry). Their equality extends throughout the connected cover by continuation along geodesics. This would give a lift of σ, a contradiction. This rules out a global reflection fixing the marked lifted seam; it is not a claim that M' has completely trivial isometry group.

The normalized pullbacks u'_j=3^{-1/2}u_j∘p are genuine eigenfunctions, vanish on lifted seams, and retain every moving-arc obstruction. Bulk QE of u'_j follows by averaging pseudodifferential observables across the three sheets; the principal symbol downstairs is the fiber average, whose Liouville integral is the original upstairs average. The lift of a small circle remains a small circle, and our asymmetry lemma applies independently. The pullbacks need not be a positive-density sequence in every eigenspace basis, but they form an orthonormal subsequence, of positive cumulative Weyl density upon completing the basis by other eigenfunctions, and hence may also be chosen fixed-circle QER by the usual theorem.

## Implications and repairs

Qualitative asymmetry, bulk QE, fixed-curve QER, absence of an actual global seam reflection, and a growing number of wavelengths in the observation arc do not suffice for mesoscopic trace equidistribution. A proposed uniform result must quantify not just exact return coincidences but near-coincidences/contact order relative to the observation scale. Excluding only global involutions or imposing qualitative curvature nonzero a.e. does not repair it. The arbitrary-flat construction applies to the C∞ category; the analytic circle already kills all exponents α>1/2 in the density-one sense. A uniform finite-type lower bound, a wavelength-scale distance from inherited nodal loci, or a full Cauchy data matrix are possible necessary refinements, not established sufficient conditions here. Ordinary fixed-mark QER and the existing weighted Cauchy-data theorem remain unaffected.

Primary references: Toth–Zelditch, arXiv:1104.4531v2, Definition 1 and §10.1; Christianson–Toth–Zelditch, arXiv:1205.0286. The new proof above is a direct reflection argument and a quantitative counterexample, not a claim of priority for the known circle or global parity obstructions.

## Trivial full isometry group: an explicit geometric improvement

The three-sheeted construction can in fact be made with Isom(M')={1}, not just no lifted seam reflection. Choose D of genus two with one boundary, with a pants decomposition whose three labelled vertices have edges A−B, A−C, and two parallel B−C edges, with the single boundary at A. Give the four internal cuffs pairwise different sufficiently short lengths, and the boundary length L strictly smaller than all of them. The collar lemma guarantees that any other simple closed interior geodesic intersecting a short cuff is longer than every marked cuff; a simple closed geodesic disjoint from the pants curves is one of the cuffs. Hence every isometry of D preserves each cuff by its unique length, and the incident label triples fix each of the three pants. The two isometries preserving individually the three distinct boundary components of a hyperbolic pair of pants are the identity and the reversal interchanging its two right-angled hexagons: the unique shortest perpendicular seams between distinct boundaries must be preserved, so an orientation-preserving isometry fixes a seam point and derivative; the hexagon reversal supplies the orientation-reversing option and no other. Choose Fenchel−Nielsen gluing twist along one internal cuff not in half-integral multiples of that cuff length (using seam endpoints as origins). Reversals on both corresponding pants cannot then agree on that cuff, since their boundary actions are s↦−s and the twist is conjugated to its negative. The sign of orientation is globally constant. Thus D has only the identity isometry. This uses elementary hyperbolic pants gluing and the classical collar lemma; it does not assume generic commensurator rigidity.

In the double M the seam C is the unique shortest primitive closed geodesic: a shortest closed geodesic is simple and any other simple geodesic either is an internal cuff or crosses a short cuff of the doubled pants decomposition, hence is longer. In the above connected three-cover M', the preimage of C consists of three length-L seams, and these are exactly its shortest geodesics. Indeed any closed geodesic projects to a closed geodesic of equal total length; one of length at most L must project to the unique shortest primitive C, with degree one. Cutting M' along its three shortest geodesics produces a connected degree-three cover D' of the first half (the S3 action is transitive) and three isometric degree-one copies of the second half D. The connected components have distinct volumes for D' versus any degree-one copy. An isometry ι of M' must preserve the union of shortest geodesics and hence D', permuting the three smaller components. On each smaller component, p∘ι=p because p restricts to isometries to the same copy of D and Isom(D) is trivial. These two local isometries to M agree on an open set and therefore globally by geodesic continuation. Now ι is a deck transformation of a cover whose stabilizer is self-normalizing in S3. Hence ι=identity.

This constructs an actual hyperbolic counterexample on a closed surface with trivial full isometry group: inherited nodal seams, exact eigenfunctions from the lower double, and admitted smooth or analytic tangent curves. No global isometry screening on the ambient cover can repair the original moving-arc quantifier. All normalizations used for the eigenbasis arguments can be converted to Round XLII probability-volume normalization by multiplying by the fixed square root of volume. In that normalization pullback itself preserves norm (the factor 3^{-1/2} above is for ordinary volume). 

## Direct refutation in the precise W4 norm

For the pushforward germ law on the selected arc the second moment of evaluation at v=0 is the normalized trace mass M_h. Evaluation at zero has Lipschitz constant one for the compact germ sup norm. For every coupling to any reference law ν in E_iso, the reverse triangle inequality in L² and monotonicity L²≤L⁴ on a probability space imply

$$
W_{4,R}(\mu,\nu|_{B_R})\ge |\sqrt{M_h}-1|.
$$

This lower bound does not depend on Gaussianity or attainment of the model-law infimum. The countersequences above have M_h→0, so liminf of the original fit defect is at least 1. For the analytic circle, α=1−δ and δ<1/2 suffice along relative-density-one odd states using the local Weyl estimate; for every odd state the pointwise derivative estimate proves it for δ<1/4. Flat contact gives all δ∈(0,1), and the tailored smooth curve defeats any prescribed shrinking positive arc scale. Replacing radius by total arc length only changes fixed constants; to match the exact lower admissibility threshold use the length h^{1−δ} and half-length h^{1−δ}/2.

## Minimal repair dictated by the theorem

Retain near-wavelength moving volume balls, but only fixed-scale moving curve arcs with length ≥r1>0 fixed before h→0. The full precise revised axiom is in MEGA-macro.md. This eliminates the exhibited vanishing-mass arc mechanism, not proves the corrected axiom. Uniform curvature nonzero almost everywhere, trivial ambient isometry group and ordinary QER cannot suffice to reinstate shrinking arcs; for finite-type contacts a rate condition relative to wavelength is needed. A finite contact bound on all inherited nodal loci is not shown sufficient for uniform mixed four-point convergence.

## Exact spectral-band crossover at critical contact

The preceding derivative bound is not merely a scaling guess. On the hyperbolic reflection double there is an explicit spectral-averaged calibration at, below and above the contact scale.

Assume an admitted curve H in the Fermi collar has height r(s)=κ s^k+o(|s|^k) with κ≠0 and arclength s, and take odd eigenfunctions with frequencies Λ≤λ_j<2Λ, now normalized in probability volume. Let N_-(Λ,2Λ) be the band count. Fix c>0, α>0 and use the same band arc |s|≤cΛ^{-α} for all j. Define
$$
A(t)=\frac{1}{3\pi}\int_{1\le |\xi|\le 2}\cos(t\xi_1)\,d\xi
=\frac23\int_1^2 \rho J_0(t\rho)\,d\rho.
$$
Then A(0)=1, |A|≤1, A(t)→0 at infinity by the Riemann−Lebesgue lemma. Its small-t expansion starts 1−5t²/8+O(t⁴).

**Band crossover theorem.** The mean over the odd eigenfunctions of their normalized arc L² masses tends to 0 if kα>1, to 1 if kα<1, and if kα=1 to
$$
1-\frac12\int_{-1}^1 A(2\kappa c^k v^k)\,dv.
$$
For sufficiently small c the last number is strictly between zero and one. This is a band average, not an assertion of exact individual critical-asymptotic behavior.

Proof. The full spectral projector K_Λ for ordinary volume in the annular frequency band has the classical local Weyl kernel, in normal coordinates near the diagonal,
$$
K_\Lambda(x,y)=(2\pi)^{-2}\int_{\Lambda\le|\xi|_x<2\Lambda}
 e^{i\langle\exp_x^{-1}y,\xi\rangle}\,d\xi+O(\Lambda),
$$
uniformly in a fixed sufficiently small neighborhood (the coordinate Jacobian amplitude equals 1+O(d(x,y)), which is harmless when distances tend to zero). This is the usual local spectral-projector parametrix for the sharp interval, obtained by subtracting the two one-sided spectral functions. Reflection commutes with the Laplacian, so the odd projector is (K_Λ(x,y)−K_Λ(x,σ y))/2. On its diagonal d(x,σx)=2|r| for a point in the seam collar. Dividing by the odd Weyl count N_-∼Vol(M)·3πΛ²/[2(2π)²] and converting to probability volume gives
$$
\frac1{N_-}\sum_{\mathrm{odd,band}}|u_j(H(s))|^2
=1-A(2\Lambda r(s))+O(\Lambda^{-1})+o(1)
$$
uniformly over the shrinking arc; the final o(1) also accounts for the relative Weyl-count and amplitude corrections. For s=cΛ^{-α}v the argument of A tends to zero when kα>1, tends to 2κc^k v^k when kα=1, and tends to infinity in magnitude for v≠0 when kα<1. Bounded convergence proves all three statements. The Taylor coefficient 5/8 follows from the uniform-annulus mean of ξ_1², which is (1/2)(15/4)/(3/2)=5/4. At small nonzero arguments A(t)<1 and is positive, giving the strict critical interval for small c. QED.

The natural threshold is therefore the physical transverse distance of an arc to its inherited nodal seam measured in wavelengths. Merely counting tangential wavelengths is insufficient.
