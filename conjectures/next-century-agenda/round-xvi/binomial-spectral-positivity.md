# Binomial Spectral Positivity
## A positive cone for aspherical L² cohomology after middle-degree concentration

**Original open research hypothesis (BSP), 27 December 2026.** The binomial/gamma basis is classical in algebraic combinatorics; the proposed application to the full Hodge heat-degree profile and to L² Betti polynomials of general aspherical manifolds is the candidate contribution, subject to independent priority review. This is a lower-confidence SSS*-track nomination, not a proof or a certified Millennium-scale result. The finite-time formulation is a stronger analytic test on a narrower geometric class, not a second independent flagship.

### 1. The canonical transform

For a closed connected oriented aspherical PL manifold M of dimension n, write

\[
 B_M(z)=\sum_{k=0}^{n}b_k^{(2)}(M)z^k,\qquad
 B_M(z)=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_j(M)z^j(1+z)^{n-2j}.
\]

Here b_k^(2) is the von Neumann dimension of reduced complex L² homology on the universal cover. Poincaré duality makes the polynomial reciprocal of formal degree n, even if its leading terms vanish. The displayed symmetric basis is triangular, hence unique. Define Γ_M(u)=Σ_j γ_j(M)u^j; equivalently B_M(z)=(1+z)^n Γ_M(z/(1+z)^2). No choice of metric, basis, generator, residual chain, or decomposition is needed. Orientation double covers remove the orientability restriction, since all dimensions scale by the degree of a finite cover.

**Conjecture BSP.** For every such M, Γ_M has nonnegative coefficients.

To relate this to analysis, for a closed smooth Riemannian M with nonpositive sectional curvature let Δ_k be the Hodge Laplacian on L² forms on its lifted universal-cover metric, and

\[
 H_k(s)=\mathrm{Tr}_\Gamma e^{-s\Delta_k},\quad
 H_M(s,z)=\sum_{k=0}^n H_k(s)z^k
          =\sum_j G_j(s)z^j(1+z)^{n-2j},\quad s>0.
\]

The trace is the integral of the fiber trace of the heat kernel on a fundamental domain. All traces are finite at positive time on a cocompact bounded-geometry universal cover. The Hodge star identifies paired degrees. The same canonical transform therefore defines G_j(s). As s tends to infinity, the spectral theorem and dominated convergence (dominate by the heat operator at any positive fixed time in the trace) show that G_j(s)→γ_j(M).

**Analytic strengthening BSP-heat (open).** For every closed nonpositively curved Riemannian manifold and every s>0, G_j(s)≥0 for all j. This is one positive-cone condition on the entire heat polynomial. It implies BSP on this metric class, not on all aspherical manifolds. Asking the individual signed spectral measures before Laplace transformation to be nonnegative is stronger again; it is NOT admitted here, and does not follow from nonnegative heat values.

### 2. Exact structural equivalences and direct major reduction

For any reciprocal nonnegative polynomial of formal degree n, let m=floor(n/2), x_k=k(n−k), and f(x_k)=b_k/binom(n,k), for 0<=k<=m. The distinct nodes x_k are increasing. Comparing the z^k coefficients gives, using falling factorials,

\[
 \frac{b_k}{\binom nk}
 =\sum_{j=0}^{k}\gamma_j
   \frac{(k)_j(n-k)_j}{(n)_{2j}}
 =\sum_{j=0}^{m}\frac{\gamma_j}{(n)_{2j}}
      \prod_{\ell=0}^{j-1}(x_k-x_\ell).
\]
The terms with j>k vanish. Consequently the Newton divided differences
\[
 f[x_0,\dots,x_j]=\frac{\gamma_j}{(n)_{2j}}
\]
are exactly the scaled gamma coefficients, expressed as Newton interpolation coefficients. This proves that the cone condition is discrete absolute positivity of the binomial-normalized degree profile in the Casimir-like coordinate k(n−k), not arbitrary pairwise monotonicity. The identity works for the heat coefficients with the same nodes.

In particular, if B(1)>0, positivity is equivalent to a unique probability mixture of **centered fair-binomial degree laws**:
\[
 \Pr(K=k)= b_k/B(1),\quad
 \Pr(J=j)=\gamma_j2^{n-2j}/B(1),\quad
 K\mid J=j \sim j+\operatorname{Bin}(n-2j,1/2).
\]
This also proves the concentration consequences
\[
 \operatorname{Var}(K)=\mathbb E(n-2J)/4\le n/4,\quad
 \mathbb E e^{v(K-n/2)}
 =\mathbb E \cosh(v/2)^{n-2J}\le \cosh(v/2)^n.
\]
These inequalities do not imply the conjectured positive mixture in reverse. For example a reciprocal polynomial can have the correct sign of its Euler value and still have a negative gamma coefficient: in formal degree 8 take b_2=b_6=1, b_3=b_5=0, b_4=0, all others zero. Then χ=2 but γ_3=−4. This is an algebraic test vector, not claimed realizable as L² homology of an aspherical manifold.

**Major reduction (self-contained after standard L² dimension properties).** If n=2m, evaluate at z=−1. Every term with j<m vanishes; the only remaining term is γ_m(−1)^m. The alternating sum of L² Betti numbers is the ordinary Euler characteristic: in a finite cellular chain complex over the group von Neumann algebra, the rank-nullity identities give cancellation of boundary-image dimensions in the alternating sum, leaving the alternating number of cells. Thus

\[
 \boxed{\gamma_m(M)=(-1)^m\chi(M).}
\]

An affirmative BSP proves the generalized Hopf–Thurston sign conjecture for every closed aspherical even-dimensional PL manifold (in particular every smooth one), and BSP-heat alone proves the nonpositive-curvature Hopf–Chern sign conjecture by taking s→∞, using Cartan–Hadamard. Neither deduction uses a new 2026 preprint. Neither nonnegative statement implies the strict negative-sectional-curvature sign >0 or the separate positive-sectional-curvature Hopf conjecture. We have not solved any of these open sign problems.

For even n, the same top gamma coefficient G_m(s)=(-1)^mχ(M) is actually constant for every s>0: in the positive part of the Hodge spectrum the polar decomposition of d gives exact/coexact pairs in adjacent degrees of equal von Neumann trace, cancelling in the supertrace. The kernel part is the Euler characteristic as above. The conjectured **other** coefficients are the new information. For example in dimension 6 with b_0=b_1=b_5=b_6=0, Γ= b_2 u²+(b_3−2b_2)u³; the last inequality is exactly Hopf. In dimension 7 under the same end-degree vanishing, Γ=b_2u²+(b_3−3b_2)u³: a new quantitative restriction even when χ=0. In dimension 8, the gamma cone contains the additional inequality b_3≥4b_2 (when the first two degrees vanish). This is not a theorem of Poincaré duality or of Euler sign alone.

### 3. Exact closure and approximation

L² Künneth gives B_(M×N)=B_M B_N. Triangular uniqueness proves Γ_(M×N)=Γ_M Γ_N, with convolution of the gamma coefficients. The same identities hold for H(s,z), G(s,u) for the product metric: the lifted product Hodge Laplacian is the sum of commuting factor operators on each bidegree, and the tensor heat traces multiply. Thus the positive cone is preserved under products without having to prove middle-degree concentration of either factor. Finite covers multiply both polynomials by their degree, so preserve signs. For finite-index normal residual towers, Lück's approximation theorem gives each γ_j as the limit of the finite-cover ordinary gamma coefficient divided by index. Finite-cover gamma coefficients themselves need not be nonnegative.

For fixed s>0, normalized heat polynomials converge along any such tower too. Indeed the heat kernel on a quotient is the sum of lifted heat kernels over the subgroup, by uniqueness of the heat solution. Integrate on a fixed fundamental domain of the original group, after normalizing by index. Normality and trivial intersection imply that every nonidentity subgroup element eventually has displacement uniformly larger than any fixed bound on that domain. Uniform Gaussian off-diagonal heat bounds for fixed s on the lifted bounded-geometry manifold dominate the periodization tail; the number of elements moving a compact fundamental domain by at most R is at most exponential in R by cocompactness. The Gaussian times this counting bound is summable. Dominated convergence leaves the identity term. Thus every G_j(s) has a canonical normal-tower approximation. This does not yield a uniform approximation rate in s or a positive finite-tower coefficient.

An additional gluing closure follows in topology. For compact aspherical oriented n-pieces with π₁-injective aspherical boundary, suppose every edge manifold in a finite graph-of-spaces gluing is L²-acyclic. Then weakly exact L² Mayer–Vietoris, induction from the piece subgroups and additivity of the von Neumann dimension give B_M=Σ_v B_(piece v). Poincaré–Lefschetz duality and the vanishing boundary exact sequence make each piece polynomial reciprocal in formal degree n. Therefore gamma coefficients add under these gluings. The usual graph-of-spaces argument with π₁-injective aspherical vertex and edge spaces makes the gluing aspherical when it is a manifold. This gives a nonmultiplicative construction rule as well as the product rule.

### 4. Two nondegenerate unconditional analytic calibrations

The key theorem is strict positivity at **all finite heat scales in every real hyperbolic dimension**, independent of the December 2026 work. We use the classical Camporesi–Higuchi Plancherel formula and elementary divided differences, not a finite numerical heat solve.

Set n>=2, N=n−1, ρ=N/2. Let C_p(s) be the heat trace on the coexact positive-spectrum p-form part, p=0,...,N. The exact partner of a coexact eigenform in the next degree is obtained by dΔ^(-1/2); this is a partial isometry commuting with Δ and the group action. Hodge star identifies C_p=C_(N−p). Hence
\[
 H_M(s,z)=(1+z) C(s,z)+ B_M(z),\qquad
 C(s,z)=\sum_{p=0}^N C_p(s)z^p.
\]
Here M is any compact quotient of real hyperbolic space of curvature −1; its volume is V. The [classical Plancherel formula](https://www.heldermann-verlag.de/jlt/jlt07/CAMPOLAT.PDF), Example 4.4, equations (61)–(62), Casimir eigenvalue in the final section, gives
\[
 \frac{C_p(s)}{\binom Np}
 =V\,c_n \int_0^\infty
 \frac{A_n(r)e^{-s(r^2+(\rho-p)^2)}}{r^2+(\rho-p)^2}\,dr
\]
for 0<=p<=floor(N/2), with c_n>0 independent of p and A_n(r)=|Γ(ir+ρ+1)/Γ(ir)|². The middle coexact representation when N=2p splits into two pieces, each of half the binomial dimension; their summed density has exactly the displayed binomial factor. The formula has no additional p-dependent normalization. Equivalently, A_n(r) is a positive constant times prod_(j=0)^ρ(r²+j²) for integral ρ, and r tanh(πr) prod_(j=0)^(m−1)(r²+(j+1/2)²) when n=2m. The normalization c_n can absorb a common constant only.

Put x_p=p(N−p), so (ρ−p)²=ρ²−x_p. For each fixed r>0, after removing positive factors independent of p, the integrand at the nodes x_p is the function
\[
 g(x)=\frac{e^{sx}}{r^2+\rho^2-x},\quad 0\le x\le \rho^2.
\]
Every derivative of g of every nonnegative order is strictly positive there: Leibniz's rule gives a sum of positive multiples of e^{sx} times inverse powers of the positive denominator, since s>0. The divided difference at any initial distinct nodes is then strictly positive (the classical generalized mean value theorem for divided differences, or iterative integral representation). It is a fixed finite linear combination of function values, so it commutes with the convergent integral. The Newton identity of Section 2, now in formal degree N, proves strict positivity of every gamma coefficient of C(s,z). Multiplication by (1+z) keeps these coefficients in formal degree n, with no change of sign. The hyperbolic L² Betti polynomial is zero in odd dimension and a positive multiple of z^(n/2) in even dimension, by the same classical Plancherel formula's discrete harmonic term, or the classical hyperbolic L² Hodge computation and Euler sign. Therefore:

**Theorem (unconditional).** For every real hyperbolic closed n-manifold, n>=2, all G_j(s)>0 for every s>0. The statement is also true for constant negative curvature of any scale by rescaling s. In even dimension the last coefficient is its signed Euler characteristic; the lower coefficients come from the continuous spectrum and are strictly positive. In odd dimension every coefficient comes from the continuous spectrum. QED.

This is a single argument uniform in dimension, with two rather different nondegenerate explicit calibrations:

**Model I — negatively curved surfaces and products.** For a closed hyperbolic surface of genus g>=2 (in fact for any smooth metric on that surface, by the same Hodge pairing and Euler formula), H_0(s)=h(s)>0 and H_1(s)=2h(s)+2g−2. Thus H(s,z)=h(s)(1+z)²+(2g−2)z. For a product of r surfaces of arbitrary genera, the gamma polynomial is exactly
\[
 \prod_{i=1}^r (h_i(s)+(2g_i-2)u).
\]
Every one of its r+1 coefficients is nonzero and positive at each finite s. In the limit s→∞ only the central term remains. Products with flat factors add a positive constant gamma polynomial in the flat directions. This includes large higher rank, nonconstant product-sectional-curvature examples, and not only middle-scalar Betti data.

**Model II — irreducible real hyperbolic three- and five-manifolds.** For n=3, the scalar Plancherel density is r²/(2π²), and the coexact one-form density is 2(r²+1)/(2π²), with eigenvalue shifts 1 and 0 respectively. Integrating the Gaussian yields, with a=V(4πs)^(-3/2),
\[
 G_0(s)=a e^{-s},\qquad
 G_1(s)=2a(1+2s-e^{-s})>0.
\]
For n=5 the coexact normalized densities, with a common positive factor c_5, are r²(r²+1), r²(r²+4), (r²+1)(r²+4); the shifts are 4, 1, 0. Let A=Vc_5∫_0^∞e^{-sr²}dr and q=1/(2s). The three gamma coefficients are exactly
\[
 G_0=A e^{-4s}(3q^2+q),\quad
 G_1=4A[e^{-s}(3q^2+4q)-e^{-4s}(3q^2+q)],
\]
\[
 G_2=A[6(3q^2+5q+4)-8e^{-s}(3q^2+4q)+2e^{-4s}(3q^2+q)].
\]
All are strictly positive by the divided-difference theorem, including the non-obvious last cancellation. These are genuinely multiple nonzero spectral coefficients in irreducible nonamenable spaces. No unverified modern theorem is used for either model. The finite computations in verify.py check the symbolic Newton denominators and moments; the proof is the continuous integral argument.

### 5. A new topological two-coefficient construction

This section deliberately separates a general, classical implication from a new external source of its hypotheses. The construction is rigorous **conditional on the stated input topology**, not a claim to have independently proved the new December Singer counterexample.

**Cut-product-double theorem.** Suppose M is a closed connected oriented aspherical (2m+1)-manifold with B_M supported in degrees m,m+1, with equal positive coefficients. Suppose F is a nonempty finite disjoint union of two-sided closed orientable π₁-injective aspherical hypersurfaces, each L²-acyclic off degree m, with total c=b_m^(2)(F)>0. Cut M along all components of F; call the possibly disconnected compact manifold C. Assume its total b=b_(m+1)^(2)(C)>0. Then there exists a closed connected oriented aspherical (4m+2)-manifold D with
\[
 B_D(z)=2u\, z^{2m}(1+z)^2+2c^2 z^{2m+1},\qquad u\ge b^2>0.
\]

**Proof.** Van Kampen applied to the cutting graph of spaces, with edge injections (each F→C injects since F→M does), gives C components π₁-injective in M. Their universal covers are contractible: the universal cover of M decomposes along the Bass–Serre tree into their simply-connected covers with contractible edge covers; ordinary reduced homology Mayer–Vietoris over finite subtrees and direct limit identify the positive-degree homology of the total space with the direct sum of the vertex-cover homologies. Hence the vertex covers are acyclic and contractible by Whitehead. L² Mayer–Vietoris for gluing C along F shows b_i(C)=0 for i outside m,m+1. Its Euler characteristic is χ(C)=χ(M)+χ(F)=(-1)^m c; thus b_m(C)=b+c. Write a=b+c. The aggregate polynomial of C is a z^m+b z^(m+1).

Remove from M×M the interiors of the product collars (F×F)×[-ε,ε]² and call the resulting manifold with boundary W (round corners in the smooth setting, or work PL). To see precisely why W is aspherical, use the cutting decomposition of each M into vertex cores C_i and edge cylinders F_a×[-ε,ε]. W is the graph of spaces with vertex spaces C_i×C_j, horizontal edge spaces F_a×C_j, vertical edge spaces C_i×F_b, and their cylinder attachments. The underlying graph is the 1-skeleton of the product of the dual cutting graph with itself, hence connected. The vertex and edge spaces are aspherical and all attachment maps π₁-injective, so the standard universal tree-of-spaces proves W aspherical. Every boundary component has type F_a×F_b×S¹. Its π₁ maps injectively to π₁(W): inclusion into M×M detects the F_a and F_b factors by injectivity in M; any remaining kernel element would be a multiple of the meridian. Under the collapse W→the underlying graph, the meridian maps to a square perimeter alternating horizontal and vertical edges, a nonempty cyclically reduced loop even when an edge of the cutting graph is a loop. It has infinite order. Therefore the remaining exponent also vanishes. The boundary is L²-acyclic by Künneth with S¹.

For W, the total L² vertex and edge degree polynomials, using subgroup induction, are
\[
 V(z)=(a z^m+b z^{m+1})^2,\qquad
 E(z)=2c z^m(a z^m+b z^{m+1}).
\]
The graph-of-spaces Mayer–Vietoris exact sequence bounds b_i(W) above by dim V_i+dim E_(i−1), so only degrees 2m,2m+1,2m+2 survive. In degree 2m+2, E itself is zero, and the vertex H_(2m+2) injects in von Neumann dimension into H_(2m+2)(W). Thus u=b_(2m+2)(W)≥b². Since the boundary is L²-acyclic, the relative and absolute groups have equal von Neumann dimensions; Poincaré–Lefschetz duality gives b_(2m)(W)=u. Removing the product collars changes Euler characteristic by χ(F×F)=c² because their boundary Euler characteristics vanish. Hence χ(W)=−c² and b_(2m+1)(W)=2u+c². Double W along its whole boundary, reversing orientation in the second copy. The two vertex spaces and π₁-injective boundary edge spaces are aspherical; its universal tree of spaces proves asphericity, and connectedness follows from W and its nonempty boundary. L² Mayer–Vietoris with acyclic edge groups multiplies all the Betti dimensions by 2. This is precisely the formula. QED.

**Application, with explicit evidence boundary.** Peng's [A seven-dimensional counterexample to the Singer conjecture](https://hexagonmath.org/pdf/2612.02336v1) (December 2026) reports a closed aspherical oriented PL 7-manifold whose only nonzero L² Betti degrees are 3 and 4. The paper's section 5 gives a colored reflection construction and the ambient cutting inequalities (5.4). Choose the wall color corresponding to a barycenter of a top six-simplex of its boundary triangulation. Its link is the barycentric subdivision of the boundary of that six-simplex. By the wall description (5.2), each component is the associated abelianization-kernel Davis manifold, with L² homology only in degree 3 by [Avramidi–Okun–Schreve, arXiv:2411.08009](https://arxiv.org/abs/2411.08009). The Eulerian h-polynomial A_7 of this flag sphere has A_7(-1)=−272, for example by the Eulerian recurrence. The right-angled Coxeter Euler characteristic is h(-1)/2^6 (sum over cliques with weights (−1/2)^size); passage to the torsion-free finite-index abelianization kernel multiplies it by its positive index. Hence c>0. The walls are two-sided, π₁-injective and aspherical by Peng's wall charts and Lemma 5.1. Cutting this color first and then all remaining colors yields b_4(C)≥ the number of chambers times b_4(chamber)>0: the cutting inequalities and vanishing of degree≥4 on the cut walls (Section 5.4) make degree 4 nonincreasing at each cut. The precise assumptions of the cut-product-double theorem therefore follow from the paper's reported construction.

We obtain m=3, a connected closed aspherical PL 14-manifold D with positive coefficients at j=6,7:
\[
 \Gamma_D(u)=2u_0 u^6+2c^2u^7,\qquad u_0=b_8^{(2)}(W)\ge b^2>0.
\]
(The symbol u_0 denotes a dimension, to distinguish it from the polynomial variable.) Its r-th Cartesian power has exactly r+1 strictly positive gamma coefficients
\[
 \gamma_{6r+j}=\binom rj(2u_0)^{r-j}(2c^2)^j,\quad 0\le j\le r.
\]
This is not merely a single gamma term, a disjoint union, or a renamed concentration theorem. The entire surgery and L² calculation above is independent of BSP. The existence of the input M uses the 2026 preprint as a reported construction, not an independently re-proved theorem; none of the major conditional reduction or unconditional hyperbolic heat calibrations use it. No smooth structure on D or residual finiteness of its group is asserted. These models motivate the conjecture for PL manifolds, as actually stated.

Further, the original reported M has Γ_M(u)=b_3u³>0, although B_M has off-middle terms. Its r-th power has nonzero degrees from 3r through 4r in dimension 7r. It defeats any proposed universal **bounded additive** width around the middle and any narrower proportional band than those endpoints; BSP survives the example by replacing concentration with a positive binomial mixture. It does not follow from, or imply, the false unrestricted Singer assertion.

### 6. Unconditional countermodels to stronger versions

**Ordinary cohomology even with flat geometry.** On the flat torus R³/Z³ take the affine maps A(x,y,z)=(x+1/2,−y+1/2,−z), B(x,y,z)=(−x,y+1/2,−z+1/2). They generate a Klein-four action: their squares and commutator are integral translations, and A, B, AB are fixed-point-free by the translations in x,y,z respectively. They preserve orientation. The quotient is a closed oriented smooth flat aspherical 3-manifold. Rational H¹ is the invariant space of the two diagonal linear parts, which is zero; duality gives ordinary polynomial 1+z³=(1+z)³−3z(1+z). Ordinary gamma positivity is false even for nonpositive sectional curvature. Its ordinary finite-base heat polynomial therefore fails positivity at large s; the universal-cover von Neumann normalization is indispensable. Its L² Betti numbers vanish (amenability, or the flat universal cover), giving no counterexample to BSP.

**Arbitrary metrics on aspherical manifolds.** On a flat n-torus for n>=3, take the nonconstant conformal metric g=e^{2f}g_flat. Integration by parts in the conformal scalar-curvature formula gives
\[
 \int R_g\,dV_g=(n-1)(n-2)\int e^{(n-2)f}|\nabla f|^2\,dV_{\rm flat}>0.
\]
The local heat coefficients are the same on the cover as on the compact base. For scalar and one-form Hodge Laplacians, the first heat coefficient is respectively R/6 and the trace of (R/6)I−Ric, by the Weitzenböck formula. Thus
\[
 G_1(s)=H_1(s)-nH_0(s)
 =-(4\pi s)^{-n/2}s\int R_g\,dV_g+O(s^{2-n/2})<0
\]
for small positive s. This kills a metric-unrestricted heat version, without touching its infinite-time L² limit. The nonpositive sectional curvature restriction is substantive, not merely for convenience.

### 7. Proof-after-proof research program and admission limits

Three distinct research directions would remain after an affirmative theorem.

1. **Geometry/topology of realization:** characterize which positive gamma profiles can occur for PD groups and closed aspherical manifolds, which extremal rays are realizable by irreducible spaces, which closure operations produce new interior profiles, and which additional constraints arise from smoothness, curvature and group finiteness. The cut-product-double theorem and its powers supply a concrete non-monomial starting family. A proof of BSP alone would not classify these profiles.
2. **Spectral geometry/operator algebras:** classify the gamma heat functions and their positive-time variation, characterize when their inverse-Laplace signed measures are genuinely positive, derive geometric inequalities for heat coefficients and controlled errors from residual towers. The normalized divided-difference law and hyperbolic Plancherel calculation suggest an explicit comparison mechanism across degrees, not merely Euler characteristic readout.
3. **Geometric group theory and combinatorial positivity:** develop a functorial gluing/local-to-global calculus for the gamma cone, extend to finite aspherical PD complexes and test mod-p analogues, investigate the relation to torsion growth and local system coefficients. Neither torsion nor characteristic-p positivity is included in BSP; exact sequence and product rules are initial tools rather than proofs of those extensions.

The program has concrete open outputs even if its central sign is proved quickly. However the cone is not known to be forced by an operator-level positivity or canonical filtration. The sign of the linear combination of traces is the hard new assertion. Existing positivity of each heat operator does not give it automatically. The most dangerous falsifier is a real degree profile from an aspherical manifold with b_(m−1)>0 and a deficient next-middle coefficient, e.g. negative γ_3 in the seven-dimensional situation with b_2>0, or a nonpositive-curvature variable-metric manifold with a negative finite-time G_j(s) despite valid L² limits. Another high-priority attack is on irreducible higher-rank symmetric spaces, where the rank-one divided-difference argument need not survive. The general BSP and the analytic strengthening may have different truth values. New literature systematic searching has not established first-ever priority. Our confidence is lower than UFZT; this is a **provisional fifth SSS*-track research candidate**, not an SSS+ claim, not an assertion of accepted mathematical status.

### Literature firewall (as of 27 December 2026)

- [OpenAI, The Singer conjecture in dimension four](https://github.com/openai/math/tree/main/preprints/The-Singer-conjecture-in-dimension-four-September-25-2026) reports four-dimensional concentration; [Hexagon 2611.01043v2](https://hexagonmath.org/pdf/2611.01043v2) extends end-degree vanishing to finitely presented integral PD groups of dimension at least three via the same boundary argument. These are not full general Singer, and are not used for the self-contained Hopf implication.
- [Peng, Hexagon 2612.02336v1](https://hexagonmath.org/pdf/2612.02336v1) reports the 7D PL counterexample explained above; its group is not residually finite, so it does not refute the residual-finite restricted conjecture. Its Euler characteristic is zero; the author distinguishes the even-dimensional sign question. We checked the stated wall/cutting mechanism (Section 5) for our conditional construction; we did not independently reconstruct the underlying non-directly-finite group algebra and thickening proofs.
- [Choi, Singer vanishing and Gal's conjecture, December 2026](https://arxiv.org/abs/2612.19833) addresses virtual-RAAG PD groups and the ordinary **h-polynomial of flag homology spheres**. Its gamma coefficients are not the gamma transform of the L² homology degree polynomial here. The binomial basis is explicitly inherited; any applicable Singer theorem gives zero or a single middle gamma term, not the multicoefficient construction or heat inequalities.
- [Avramidi–Okun–Schreve, Homology growth, hyperbolization, and fibering](https://arxiv.org/abs/2301.06112) and [Mod p and torsion homology growth](https://arxiv.org/abs/2003.01020) establish related off-middle homology-growth phenomena (and rationally acyclic versus genuinely contractible universal covers must be distinguished). They do not establish negativity of a gamma coefficient of the ordinary complex L² homology in our class.
- [Classical Camporesi–Higuchi p-form Plancherel formula](https://doi.org/10.1016/0393-0440(94)90047-7) is mature input to the hyperbolic theorem; the divided-difference/gamma inference is the new derivation. The original Hopf sign question for closed nonpositively curved even manifolds, and its generalized aspherical form, are distinguished from the positive sectional curvature claims of [arXiv:2609.11980](https://arxiv.org/abs/2609.11980) and [2612.19318](https://arxiv.org/abs/2612.19318), which do not decide this conjecture. See [Di Cerbo–Pardini, On the Hopf problem](https://arxiv.org/abs/2310.03129) for the algebraic-geometric connection (the two sign versions should not be conflated).
