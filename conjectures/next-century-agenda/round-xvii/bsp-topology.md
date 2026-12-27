# BSP at infinite time: low dimensions, Coxeter–Gal relation, and link transforms

Round XVII, 27 December 2026. This is an audit of the existing Original BSP hypothesis. No verified closed aspherical manifold with a negative BSP gamma coefficient in dimension 6, 7, or 8 is established here. We make the exact relation to combinatorial Gal positivity more explicit, and distinguish the recent proof reports from unconditional observations.

## 1. The first low-dimensional tests

For a closed aspherical connected oriented PL n-manifold M (smooth is included), let b_i denote its ordinary complex L²-Betti numbers and write B(z)=Σ_i b_i z^i=Σ_j γ_j z^j(1+z)^(n−2j). By the group being infinite (when n>0) and duality, b_0=b_n=0. The December 2026 [Alderliefste end-degree vanishing preprint, v2](https://hexagonmath.org/pdf/2611.01043v2), based on OpenAI's four-dimensional Singer argument, **reports** b_1=b_(n−1)=0 in every integral PD dimension n≥3. We do not rely on its unverified status for any new unconditional theorem; the following formulas require these end-degree vanishings and are entirely elementary.

| n | gamma coordinates after end-degree vanishings | necessary and sufficient BSP inequality |
|---:|---|---|
| 6 | γ_2=b_2, γ_3=b_3−2b_2 | b_3≥2b_2 (equals the Hopf sign here) |
| 7 | γ_2=b_2, γ_3=b_3−3b_2 | b_3≥3b_2 |
| 8 | γ_2=b_2, γ_3=b_3−4b_2, γ_4=b_4−2b_3+2b_2 | b_3≥4b_2 and b_4≥2b_3−2b_2 |

In n=8 a pure middle-neighbor pair b_3=b_5>0 with b_4=0 would already refute BSP and even Hopf. A nonzero b_2 with insufficient b_3 can refute BSP while preserving Hopf. These are algebraic potential falsifiers, not claimed realizable Betti profiles. The product rule from XVI makes products of existing positive-profile factors remain gamma-positive. In particular the reported [Peng 7D Singer counterexample](https://hexagonmath.org/pdf/2612.02336v1) has B=b z³(1+z), b>0; multiplying by any closed aspherical surface or by an L²-acyclic circle cannot create a violation. Powers increase the off-middle width, but the gamma polynomial remains a monomial. The cut-product-double theorem of XVI gives two positive coefficients, not a negative one.

## 2. Construction audit and latest literature

- [Choi, 12 December 2026, arXiv:2612.19833](https://arxiv.org/abs/2612.19833), Theorems 1.1–1.2, reports both ordinary-complex and F₂ Singer vanishing for finite aspherical Poincaré duality complexes over F₂ with virtually RAAG-embedded groups. It explicitly applies to flag homology spheres and reports Gal positivity. If accepted, ordinary BSP follows for those Davis manifolds because the L² polynomial is either a single middle monomial or zero. This is a **narrower** class than all aspherical PL manifolds. We have not independently reconstructed Choi's new proof; it is a literature boundary, not a load-bearing input.
- Peng's December 2026 aspherical PL 7-manifold construction is nonresidually finite by the explicit one-sided inverse over F₂ group algebra; the author's Theorem A states b_3=b_4>0 and other degrees zero. This is outside the virtual-RAAG class and is not a counterexample to the nonnegative gamma cone. Its Theorem C constructs compact aspherical (2k−1)-thickenings of certain k-dimensional complexes with b_k>0. In particular the k=4 case saves one dimension and produces the 7D adjacent-central-pair model. Producing a 6D detecting degree 4, or an 8D detecting degree 5, would require a **two-dimensional** saving, beyond that theorem. Producing b_2>0 in dimension 7 would require a different mechanism. Simple reflection/single-dimensional saving is not sufficient.
- [Avramidi–Okun–Schreve, Homology growth, hyperbolization, and fibering](https://arxiv.org/abs/2301.06112) supplies important rationally acyclic universal-cover examples and mod-p growth via hyperbolic reflection. Rational acyclicity does not imply actual contractibility of the universal cover; an ordinary complex L² example on a rationally aspherical manifold is not automatically one in the BSP domain. Their [odd mod-p homology growth in NPC manifolds](https://arxiv.org/abs/2003.01020) concerns a different coefficient field; [edge subdivisions and L² homology](https://arxiv.org/abs/2411.08009) also separates torsion growth from ordinary-complex Betti growth. None of those quoted examples supplies a proved negative ordinary gamma coefficient in the domain of BSP.
- The gluing rule of XVI has acyclic-boundary hypotheses. Standard attempts to cross the cut 7D blocks with an interval and glue them along F×S¹ boundaries do not create a new degree-five L² block: if one closes by forming genuine mapping tori of the pieces, the result has vanishing L²-Betti numbers (mapping torus theorem); pieces of type F⁶×compact aspherical surface with nonempty boundary and middle-only L² homology of F give only degree 4, and F×S¹ is L²-acyclic. This observation only excludes such specified constructions, not arbitrary graph-of-spaces gluings.

No confirmed example across these corridors gives the required b_2>0 with deficient neighboring mass. This remains a falsifiable, genuinely unresolved low-dimensional test. No restriction of the topological BSP statement is justified by the present evidence.

## 3. Exact top coefficient comparison with Gal's h-polynomial

Let L be a flag triangulation of an (n−1)-sphere, W_L the right-angled Coxeter group, and M_L=Σ_L/Γ the Davis manifold for a torsion-free finite-index Γ (take an oriented subgroup if necessary). Let
\[
 f_L(t)=\sum_{\sigma\in L}t^{|\sigma|},\qquad
 h_L(z)=(1-z)^n f_L(z/(1-z)).
\]
The empty face is included. The usual rational orbifold Euler characteristic of W_L, by the cubical cell stabilizers (a simplex of size k contributes reciprocal stabilizer order 2^k with sign (−1)^k), is χ(W_L)=f_L(−1/2)=2^(−n)h_L(−1). See [Davis–Okun](https://arxiv.org/abs/math/0102104). Pass to the subgroup by finite index: χ(M_L)=[W_L:Γ]χ(W_L).

Gal's polynomial uses the same abstract binomial basis but applies it to h_L, not B_M: write h_L(z)=Σ_j g_j^Gal(L) z^j(1+z)^(n−2j). For even n=2m,
\[
 \boxed{\gamma_m^{BSP}(M_L)=[W_L:\Gamma]\,2^{-2m}g_m^{Gal}(L).}
\]
The identity follows by evaluation at z=−1 on both polynomials, independently of Singer or Gal positivity. It identifies only the Euler endpoint.

**Exact nonrecoverability example.** A flag polygon C_a (a≥5) has h=(1+z)^2+(a−4)z, and the right-angled reflection group of the hyperbolic a-gon has L²-Betti polynomial (a−4)z/4, from hyperbolic surface L² cohomology and χ_orb=1−a/4. Joins of links correspond to direct products of the RACG groups and multiply their h-polynomials and L² Betti polynomials. Consider L_1=C_5*C_10 and L_2=C_6*C_7, both flag 3-spheres. Their normalized ordinary L² Betti polynomials are identically 6z²/16, but
\[
 g^{Gal}(L_1)=(1,7,6),\qquad g^{Gal}(L_2)=(1,5,6).
\]
Actual closed oriented Davis manifolds can be chosen with the same subgroup index, by taking the torsion-free oriented finite-index surface factors and then further finite surface covers to a common (multiple) index. They have exactly equal B_M but unequal Gal vectors. This is an unconditional distinction of information content, not a claim that the conjectures' truth values are logically independent. In odd dimension an even simpler example uses C_5*S⁰: Gal coefficients are (1,1), but the Davis B is zero by the infinite-dihedral L²-acyclic factor.

## 4. A complete triangular link transform

The top endpoint extends to an exact relation across **all links**. This makes precise both the additional information available from a Coxeter family and the reason positivity of its top Euler endpoint does not automatically prove Gal's whole vector.

For 0≤j≤floor(n/2) set k=n−2j, and define T_j(L) as the sum of the top Gal coefficients of the links of all faces σ with |σ|=k. Such a link has formal degree 2j. In the empty complex link of a facet use g_0=1. The identity
\[
 \sum_{|\sigma|=k} f_{\operatorname{lk}\sigma}(t)=f_L^{(k)}(t)/k!
\]
is exact by counting each extending face with all choices of its k-vertex subface. Hence if the links are flag spheres (as here),
\[
 T_j=(-1)^j\,2^{2j}\frac{f_L^{(n-2j)}(-1/2)}{(n-2j)!}.
\]
This is also a sum of top BSP coefficients of the Davis manifolds of the links, rescaled by 2^(2j)/their respective finite indices, using Section 3 even-degree identity.

Let y=1+2t. Since f(t)=(1+t)^n h(t/(1+t)),
\[
 f_L((y-1)/2)=\sum_{h=0}^{\lfloor n/2\rfloor}g_h^{Gal}4^{-h}
                                  (y^2-1)^h y^{n-2h}.
\]
The coefficient of y^(n−2j) is Σ_(h≥j) (−1)^j 4^(−h) binom(h,j) g_h^Gal, while the derivative at t=−1 supplies 2^(n−2j) times that coefficient. Thus
\[
 \boxed{T_j=\sum_{h\ge j}2^{n-2h}\binom hj g_h^{Gal}},\qquad
 \sum_j T_j x^j=\sum_h 2^{n-2h}g_h^{Gal}(1+x)^h.
\]
The full Gal vector is recovered by the inverse triangular transform, or explicitly
\[
 g_h^{Gal}=2^{2h-n}\sum_{j\ge h}(-1)^{j-h}\binom jh T_j.
\]

This is a continuum-independent exact combinatorial bridge to the family of top BSP invariants. It does not turn nonnegativity of every T_j into Gal positivity, because the inverse uses alternating coefficients. For example formal n=6, g=(1,1,−1,3) has a negative entry, yet T=(79,17,5,3) is nonnegative and h has nonnegative coefficients. This is an algebraic warning, not an asserted flag sphere. Choi's reported full Gal theorem uses much more than the top link signs, and is not re-proved by this identity. Conversely, positivity of the entire h-polynomial gamma vector does not identify the B_M polynomial, as Section 3 shows that even the reverse recovery from B_M fails. The distinction is between invariant data and logical implication, and must be maintained.

The new exact link transform offers a concrete follow-up: study which additional compatible inequalities on the link families force positivity under translation by −1 of the T-generating polynomial, and whether cochain assemblies give that stronger structure. It does not nominate a second SSS-track conjecture.
