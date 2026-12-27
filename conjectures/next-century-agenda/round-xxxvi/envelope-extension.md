# ACR on continuous, USC, Borel and arbitrary bounded action profiles

## 1. Precise statement

Let X be one of the finite simple compact domains or ideal complete simply connected pinched negatively curved manifolds of ACR, with its compact probe space B, action embedding J(x)(b)=a_b(x), and specified affine isometry group action. Write C(B) for continuous real profiles, USC_b(B) for bounded upper-semicontinuous real profiles, Bor_b(B) for bounded Borel real profiles, and ℓ∞(B) for all bounded real profiles, each with the full pointwise sup metric (not an essential-supremum quotient). Recall RC: a locally Lipschitz retraction P to X fixing J_X and respecting the specified action has the universal property that every locally nonexpanding Riemannian n-probe F has |Jac(PF)|≤1 a.e., with equality implying orthogonal derivative. The probe formulation does not require Banach differentiability.

**Theorem (bounded-profile equivalence).** In both ACR sectors there is a canonical, nonlinear, 1-Lipschitz, action-equivariant map

    S_X: ℓ∞(B) → C(B)

which fixes the entire geometric sheet J(X). Consequently ACR existence is exactly equivalent on all four displayed metric spaces, including the rigid equality clause. Their calibration distortions d_cal are also identical, even when the loci are empty or the distortion infimum is not attained. Moreover S_X maps bounded sup-norm balls into equicontinuous bounded subsets of C(B) (hence relatively compact by Arzelà–Ascoli). This equivalence holds for the existence question, not extension of arbitrary previously prescribed values on all continuous profiles.

## 2. The canonical lower geometric envelope

For u∈ℓ∞(B), put

    c_u(x)=sup_{b∈B}(a_b(x)−u(b)),
    S_X(u)(b)=sup_{x∈X}(a_b(x)−c_u(x)).            (1)

The max-plus order projection itself is classical: Cohen–Gaubert–Quadrat, [Duality and separation theorems in idempotent semimodules](https://arxiv.org/abs/math/0212294), describes the maximal cone element below a given input as a supremum of shifted generators. The substantive use here is the visual-boundary regularization and exact action-space critical attainment. This supremum is taken over all downward constant translates of geometric profiles that are pointwise below u. It is finite: every term is at most u(b), and fixing x₀ gives the lower bound a_b(x₀)−c_u(x₀), which is uniformly bounded on compact B. In the ideal normalized chart J(o)=0, the lower bound is exactly inf_B u. No measurability assumption on u is needed to form these pointwise suprema.

Three elementary algebraic facts:

- Since |c_u(x)−c_v(x)|≤||u−v||∞, taking suprema proves ||S_Xu−S_Xv||∞≤||u−v||∞.
- S_X u≤u; if u=J(y), the choice x=y has c_u(y)=0 and gives the reverse inequality. Thus S_X J=J. More generally c_{S_Xu}(x)=c_u(x), since S_Xu≤u and S_Xu≥J(x)−c_u(x). Hence S_X is idempotent; it is an order projection onto its max-plus geometric envelope image, not onto all of C(B).
- Every affine deck action has the form Tu(b)=u(g⁻¹b)+β_g(b), with β_g continuous and T J(x)=J(gx). Then c_{Tu}(gx)=c_u(x) by cancellation of β_g and bijectivity of the boundary relabeling. Changing variables in (1) proves S_X(Tu)=T S_X(u). The same proof handles chart translation and finite boundary-preserving isometries.

It remains to prove that the output is continuous, which is the substantive point in the ideal sector.

## 3. Finite compact sector

For a finite-domain distance action, every a_b(x)=d(x,b) is 1-Lipschitz as a function of b with respect to d_X restricted to ∂X. All terms a_b(x)−c_u(x) inherit the same Lipschitz bound. Their supremum is finite and hence 1-Lipschitz. Thus S_X has continuous output with common modulus d_X(b,b'), uniformly in u. If a fixed continuous chart normalization has been subtracted, add its modulus. Compactness of X also gives the result directly by uniform equicontinuity.

An alternative finite-domain map is the lower distance envelope R_X(u)(b)=inf_{c∈B}(u(c)+d_X(b,c)), which is likewise nonexpanding and fixes J_X by the triangle inequality. The single formula (1), however, works in both sectors.

## 4. Ideal sector: uniform visual modulus

Normalize at o and suppose sec≤−a²<0. Since X is complete simply connected, it is proper CAT(−a²). Its visual/Gromov compactification is compact and the extended Gromov product is continuous on it off the boundary diagonal, with infinite value on that diagonal. We use the stronger standard CAT(−1) fact, after rescaling distances by a: Nica–Špakula, [Strong hyperbolicity](https://arxiv.org/abs/1408.0250), [published version](https://ems.press/journals/ggd/articles/14057), prove that proper CAT(−1) spaces are strongly hyperbolic, so the Gromov product extends continuously and its exponential kernel satisfies the triangle inequality. Specifically

    K_o(x,y)=exp(−a(x|y)_o)

satisfies K_o(x,z)≤K_o(x,y)+K_o(y,z) for all compactification points by continuous extension of the interior inequality. On B×B it is the visual metric ρ_o, and consequently |K_o(x,ξ)−K_o(x,η)|≤ρ_o(ξ,η). This is stronger than the merely coarse δ-hyperbolic inequality, which would not suffice here without additional work.

The Busemann convention of ACR gives exactly J(x)(ξ)=d(o,x)−2(x|ξ)_o. Also sup_ξ J(x)(ξ)=d(o,x), by choosing the endpoint opposite to x on the line through o. Therefore

    inf_B u ≤ d(o,x)−c_u(x) ≤ sup_B u.

Exponentiating (1) and using monotonicity of exp yields the exact formula

    exp(a S_X(u)(ξ)/2)
       = sup_x exp(a[d(o,x)−c_u(x)]/2) K_o(x,ξ).    (2)

Each term in (2) has Lipschitz constant at most exp(a sup u/2) with respect to ρ_o. The finite supremum has the same Lipschitz bound. The x=o term gives exp(a inf u/2) as a positive lower bound. Taking logarithms gives the quantitative estimate

    |S_X(u)(ξ)−S_X(u)(η)|
       ≤ (2/a) exp(a osc(u)/2) ρ_o(ξ,η).          (3)

This proves continuity even for entirely arbitrary bounded input profiles, and uniform equicontinuity on bounded input balls. It uses the precise Busemann sign and the strong hyperbolicity kernel; no continuity of u is hidden in the supremum. In particular Arzelà–Ascoli proves relative compactness of the image of each sup-norm ball, as the output also lies between inf u and sup u.

For an alternative check using only standard visual convergence, take ξ_k→ξ and approximate maximizing x_k. If x_k remains bounded, the normalized Busemann profiles are equicontinuous. If x_k escapes, take a visual limit ζ. When ζ=ξ, the product (x_k|ξ_k)_o tends to infinity and the selected term tends to minus infinity (since d−c_u is bounded), contradicting S_X(u)≥inf u. When ζ≠ξ, off-diagonal continuity gives (x_k|ξ_k)_o−(x_k|ξ)_o→0. The same x_k term is at most S_X(u)(ξ), proving upper semicontinuity. Lower semicontinuity follows immediately from the supremum of continuous functions. This is consistent with the quantitative proof (2)–(3).

One can check the standard mixed-point continuity in this alternative argument directly: in a CAT(0) space, for y in a fixed compact set and x at distance r from o, let z_T be the point at distance T≤r toward x. Set b_r=d(y,x)−r and b_T=d(y,z_T)−T. Triangle inequality and CAT(0) squared-distance convexity give 0≤b_T−b_r≤d(o,y)²/(2T). Thus visual convergence x_k→ζ implies d(y,x_k)−d(o,x_k)→b_ζ(y), uniformly for y in compact sets. If ξ_k→ξ≠ζ, the products stay bounded by hyperbolicity and the rays from x_k to ξ_k pass through a fixed bounded set by thin triangles. A subsequence of such intermediate points y_k converges to y on the line ζ↔ξ. The sum d(x_k,y_k)−d(o,x_k)+b_{ξ_k}(y_k) converges to b_ζ(y)+b_ξ(y)=−2(ζ|ξ)_o. This gives exactly the needed off-diagonal continuity, also recorded in Lemma 5.3 of [Compactification of a diagonal action](https://publicacions.iec.cat/repository/pdf/00000506/00000056.pdf). The strong-hyperbolicity theorem is the primary external input to the stronger modulus (3).

## 5. RC, rigidity, and exact distortion equivalence

Let P_C:C(B)→X satisfy ACR on continuous profiles. Define P_all=P_C∘S_X. It is locally Lipschitz because S_X is globally nonexpanding, fixes the geometric sheet by §2, and is equivariant. For any locally nonexpanding Riemannian n-probe F into ℓ∞(B), the map S_X∘F is a locally nonexpanding probe into C(B). Thus RC for P_C applies to the actual composite P_all F, including the equality implication on its finite-dimensional derivative. This is literal equality of the tested compositions, not a chain-rule argument through a non-differentiable envelope. Restrictions give the two intermediate classes of profiles. Conversely a retraction on any larger space restricts to C(B), retaining all the defining properties. ACR existence is therefore equivalent on all four spaces.

The same argument works for locally Lipschitz equivariant retractions without RC. Let d_D(P) be the supremum of the essential upper absolute n-Jacobians over the specified probes into profile space D. Restriction implies d_cal(C)≤d_cal(D). Extension by S_X satisfies d_D(P_C∘S_X)≤d_C(P_C), yielding d_cal(D)≤d_cal(C), also in the empty-locus or infinite-distortion cases. This proves equality of the infima. It does not assert that d(P_C∘S_X)=d(P_C) for each chosen P_C, because S_X need not fix all continuous profiles. If the distortion budget one is attained with rigid equality in any sector, it is attained with rigidity in all sectors by restriction or composition. Thus existing Euclidean finite models and hyperbolic and rank-one symmetric continuous-profile models extend to every bounded profile with no new Jacobian calculation.

For completeness, the usual upper-semicontinuous envelope of arbitrary bounded functions is also nonexpanding and equivariant under homeomorphisms and continuous additive cocycles: define Uu(b)=lim_{r↓0} sup_{d(b,c)<r}u(c). It fixes USC. This alone would give equivalence of USC and Borel, but not equivalence with C; the geometric envelope (1) resolves precisely that stronger issue.

## 6. Sharp limits: no ambient retraction, no full naturality

**No nonexpanding retraction fixing all continuous profiles.** Let B be a sphere of positive dimension and K a closed hemisphere. Set u=1_K, an upper-semicontinuous profile. Suppose T:USC_b(B)→C(B) were 1-Lipschitz and fixed every continuous function. At a point b where u is locally constant c∈{0,1}, choose a continuous bump φ∈[0,1], supported in that constant neighborhood and equal to 1 at b. The continuous functions f_±=c±φ satisfy ||u−f_±||∞≤1. Nonexpansion and T(f_±)=f_± force T(u)(b)=c. Thus T(u) is 1 throughout the interior of K and 0 throughout its exterior, with incompatible limiting values at their common boundary. Contradiction. The same obstruction holds for Borel or arbitrary bounded domain. Formula (1) avoids it precisely because it fixes only geometric sheets, not all continuous functions. We have not proved that an individually chosen continuous-profile ACR retraction can be extended agreeing with all its old values; our equivalence is an existence and distortion statement.

**Negative curvature matters for this formula.** In the Euclidean ideal linear model J(x)(ξ)=−〈ξ,x〉, outside ACR's stated ideal sector, let u be one except u(ξ₀)=0. For ξ≠ξ₀ choose x=−tξ. For large t, c_u(x)=t−1, since the value at ξ₀ is smaller and the maximum t of J occurs at ξ≠ξ₀. Hence S(u)(ξ)=1, whereas S(u)(ξ₀)=0 because it is bounded above by u and the zero profile is below u. This discontinuity illustrates why the strong negative-curvature visual kernel, not only a generic Banach embedding, matters in §4. It does not refute the finite Euclidean result or any extension theorem for other specially chosen maps.

**Finite-to-ideal and finite-to-finite E interfaces.** Let E_YX(u)(b)=inf_{z∈∂Y}[u(z)+a_b^X(z)] for an allowed nested compact convex domain Y. For an arbitrary bounded input, this is continuous in b because the family a_b^X(z) is uniformly continuous in b uniformly over compact z∈∂Y; differences of infima are bounded by the supremum of these differences. The map remains 1-Lipschitz, action-compatible and fixes J_Y as J_X|_Y. Nested E maps still associate on arbitrary bounded inputs by swapping the two infima and using the signed geodesic exit identity of the original architecture. In this setting one can also compute the envelope offsets exactly:

    c^X_{E_YX u}(x)
      = sup_b sup_{z∈∂Y}[a_b^X(x)−a_b^X(z)−u(z)]
      = sup_{z∈∂Y}[d_X(x,z)−u(z)].

The last equality uses signed-distance realization by a probe on the extension of the geodesic from x away from z or from z away from x as appropriate: choose an exit/ideal point beyond z along the geodesic from x to z to make a_b(x)−a_b(z)=d_X(x,z). Thus for x∈Y the offset is the original c^Y_u(x), and S_X E_YX agrees with E_YX S_Y on every actual geometric sheet, but not on all profiles.

**Explicit noncommutation even for continuous input.** Take Y the Euclidean unit disk, X the radius-two disk, z±=±e₁, and u(z)=d(z,{z+,z−}) on ∂Y. Triangle inequality gives sup_z[d(x,z)−u(z)]=max(d(x,z+),d(x,z−)) for every x∈X (the maximum is attained at a pole z±). At b=2e₂, choose x=−2e₂ in S_X E_YX to get

    (S_X E_YX u)(b) ≥ 4−√5.

In the reverse order (E_YX S_Yu)(b)≤1+S_Yu(e₂). For x∈Y with r=|x|≤1, the numerator d(x,e₂) is at most r+1, and max(d(x,z+),d(x,z−))≥√(r²+1) by averaging the two squared distances. Thus S_Yu(e₂)≤2−√2 and

    (E_YX S_Yu)(b) ≤ 3−√2 < 4−√5.

Therefore these two envelope/extension operations do not commute on all continuous profiles. The theorem supplies the needed equivariant existence equivalence and exact distortion comparison, not a functorial selection of retractions across all ambient domains. This distinction preserves the genuine open geometric content of ACR.

## 7. Exact marked-length dilation is attained, not merely an infimum

Let X,Y be universal covers of closed pinched negatively curved manifolds with common marked free cocompact Γ-action as in Round XXXV, dominance.md. Normalize X's Busemann functions b_ξ at o and put L=sup_(g≠1) ℓ_X(g)/ℓ_Y(g). The additive orbit estimate proved there using a fixed finite correction set is

    d_X(o,go)≤L d_Y(y₀,gy₀)+C.

For clarity this uses two independent axial deck elements with disjoint endpoints, so choosing h from {1,h₁,h₂} bounds (gh o | (gh)^(-1)o)_o uniformly. The hyperbolic triangle induction gives ℓ_X(gh)≥d_X(o,gh o)−C₁. The length-ratio definition, triangle inequality in Y and finiteness of the correction set yield the displayed estimate; see the full proof in [Round XXXV](../round-xxxv/dominance.md). It is independent of ACR.

Then F_L(y)(ξ)=inf_g[b_ξ(go)+L d_Y(y,gy₀)] is uniformly bounded in ξ at each y: the additive estimate gives a lower bound −C−L d_Y(y,y₀) and the g=1 term upper bounds it by L d_Y(y,y₀). It is upper semicontinuous in ξ as an infimum of continuous profiles, is L-Lipschitz in the full sup norm (difference of infima of L-Lipschitz functions has the same bound), and is affine equivariant by substitution g=hk under deck translation h. Round XXXV showed it need not be continuous.

**Unconditional attainment theorem.** Define F*_L(y)=S_X(F_L(y)). By (1)–(3) this is a C(B)-valued equivariant L-Lipschitz probe. Each output is continuous, and continuity in y as a C(B)-valued map follows from its sup-norm Lipschitz bound. The lower bound on the Lipschitz constant of every equivariant probe remains exact: evaluation at the attracting endpoint of g^k followed by k→∞ gives ℓ_X(g)≤Lip(F) ℓ_Y(g). Consequently the infimum in Round XXXV is a **minimum**. This repairs the precise critical-envelope defect without pretending that the raw McShane envelope is continuous. It does not assert an optimal L-Lipschitz map Y→X: the target of F*_L is the action space C(B), and a determinant bound on a retraction is not a length bound.

## 8. Full conditional equality rigidity, without Banach differentiability

For equal dimensions and a rigid budget-one ACR retraction P_C of X, scale Y's metric tensor by L² and compose P_C with F*_L. This is now an actual, not limiting, admissible probe, so the quotient map induces the marking, is a homotopy equivalence of closed aspherical manifolds and has mod-2 degree one. The area formula gives

    Vol(X/Γ) ≤ ∫_(Y/Γ) |Jac_(g_Y,g_X)(P_C F*_L)| ≤ L^n Vol(Y/Γ).

If equality holds then on the scaled source the Jacobian is one almost everywhere, so RC forces derivative to be a linear isometry there. The quotient map is locally Lipschitz, hence is globally 1-Lipschitz in the length metrics (the a.e. derivative bound implies this via coordinate mollification and curve approximation); degree one and equal volumes imply it is a marked isometry. One direct justification of the last assertion is that a surjective nonexpanding map preserves all measurable volumes when the total volumes agree: for any Borel domain subset, the image measure cannot exceed its volume, and surjectivity makes the difference on a complementary subset force equality. If two distinct points shared an image, disjoint sufficiently small balls around them would map into the same ball, with the two source-ball volumes summing to more than the target-ball volume, violating volume preservation. Thus the map is a homeomorphism. Here is a purely metric way to get the inverse length bound. Fix δ>0. If two sufficiently close source points at distance 2r had images at distance ≤2r(1−δ), their disjoint open r-balls would map into two target r-balls whose intersection contains the ball of radius δr centered at the midpoint of the minimizing target geodesic. Uniform small-ball asymptotics on the compact manifolds show that the total volume of the two source balls is 2ω_n r^n(1+O(r²)), while the volume of the target union is at most 2ω_n r^n(1+O(r²))−ω_n(δr)^n(1+O(r²)), a contradiction for sufficiently small r with δ fixed. Thus target distances are at least (1−δ) times source distances at uniformly small source distances. Uniform continuity of the inverse on the compact quotient then gives a local inverse Lipschitz bound 1/(1−δ) at sufficiently small target distances. Subdivide target paths into such intervals and let δ↓0 to obtain the global inverse length inequality. In particular no orientation assumption is necessary.

For marked dominance ℓ_Y≥ℓ_X we have L≤1. If Vol(Y/Γ)=Vol(X/Γ)>0, the displayed inequality forces L=1 and gives a marked isometry of the original metrics. Thus **the original continuous-profile ACR now implies the full marked-volume inequality and equality rigidity**, without a stronger Borel axiom. An infimum d_cal(X)=1 without rigid attainment still implies the volume inequality only, not equality rigidity. The exact action probe also yields the unconditional comparison Vol(X)≤d_cal(X)L^n Vol(Y) by composing with any finite-budget retraction and infimizing; the two-sided near-equality volume sandwich from Round XXXV is unchanged.

All compositions tested for RC take finite-dimensional Riemannian source and target; no nonseparable target differentiation, Fubini over arbitrary profiles or assumed extension of the original prescribed P_C is used. Even arbitrary bounded (possibly nonmeasurable) profiles first become continuous by S_X. The comparator's classical max-plus algebra and the earlier BI/Ruan Borel/L∞ explicit models are credited; the new bridge is its regularization of the full marked Busemann action and use in the critical-scale rigidity reduction.
