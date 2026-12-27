# Local knotting defeats standard enhanced cobordism maps

**Status:** unconditional deduction using established knot-theoretic inputs; not a slice–ribbon counterexample and not an assertion about every equivariant, involutive, or exterior-sensitive invariant. After the object-level Round XXIII obstruction, this is an infinite-fiber obstruction for actual standard cobordism-induced maps with a fixed boundary.

## 1. Infinite fibers with fixed, even nontrivial, boundary

Let D⊂B⁴ be any smooth slice disk for K⊂S³. Let S_m⊂S⁴ be the Artin spin of the connected sum of m right-handed trefoils (m=0 denotes the unknotted 2-sphere). Perform local knotting, replacing a standard little interior disk by a punctured S_m, to obtain D_m. This changes no boundary knot; for instance one may fix the nontrivial square knot and start with its standard ribbon disk. We claim:

* D_m have pairwise distinct exterior Alexander modules and are pairwise nonisotopic rel boundary.
* Their ordinary Khovanov disk maps agree up to sign, and their standard decorated hat knot Floer slice-disk maps agree over F₂.
* The same local-annulus obstruction extends to the standard graded universal rank-two sl₂ deformation, and the usual grading-preserving CFK∞ self-concordance map of U.

The last statement refers to the specified standard maps only, not to arbitrary additional decoration or structure.

## 2. Distinguish the exteriors by an exact module calculation

Write E_D for the compact disk exterior and M_D=H₁(Ẽ_D;Q), with infinite cyclic cover via the meridian, module over Λ=Q[t,t^{-1}]. The local-knotting gluing along the unknot exterior (solid torus) has connected lifts, because the meridian maps onto Z on each piece. The infinite cyclic cover of the gluing solid torus is contractible. Mayer–Vietoris gives a direct sum of Alexander modules: the map H₀ of the intersection to the direct sum of H₀ of the connected lifted pieces is injective, and H₁ of the intersection is zero. Removing or capping the standard little disk ball does not alter the Alexander module, by the same argument (the standard disk exterior has cyclic-cover H₁ zero). Thus

    M_{D_m} ≅ M_D ⊕ M_{S_m}.

Artin spinning preserves the meridian-marked classical knot group; equivalently its meridian infinite cyclic cover has the same abelianized kernel. This is classical, see [Friedman, Knot spinning](https://arxiv.org/abs/math/0410606). The Alexander module of a trefoil over Q is Λ/(t²−t+1) (one may compute via the usual trefoil presentation or Seifert matrix). Connected sum of classical knots gives direct sum by the same annulus Mayer–Vietoris argument. Consequently with Φ₆=t²−t+1,

    dim_Q (M_{D_m}/Φ₆ M_{D_m}) = dim_Q (M_D/Φ₆ M_D)+2m.

These dimensions are finite since the exterior is a finite CW complex and its cyclic cellular complex is made of finitely generated free Λ-modules. They distinguish every pair. Even if an unoriented isotopy inverted the meridian, Φ₆ is reciprocal up to unit, so the dimension still distinguishes. This proof uses group and module data of the exterior, not a polynomial knot invariant of the fixed boundary K. The disks are not asserted to be ribbon or to have homeomorphic exteriors.

## 3. Standard induced maps are insensitive to the inserted knot

Ordinary Khovanov: Hayden–Sundberg [2108.04810](https://arxiv.org/abs/2108.04810), published [Theorem 2.5](https://www.degruyterbrill.com/document/doi/10.1515/crelle-2024-0001/html), prove invariance of the usual Khovanov cobordism map under local knotting by a 2-knot. Apply directly to D_m. This is credited prior work, not an original proof of their theorem.

Decorated knot Floer: puncturing S_m twice gives a self-concordance C_m:U→U of the unknot in S³×I, with standard two-arc decoration. By [Juhász–Marengon](https://arxiv.org/abs/1509.02738), the decorated concordance map on hat HFK has a filtered extension inducing the identity on the limiting Heegaard Floer homology. For the unknot, HFKhat(U)=F₂ and the spectral sequence is one-dimensional throughout. Thus the map is nonzero, hence identity. Move the local knotting to the incoming puncture of D regarded as a decorated concordance U→K and choose the consistent standard decoration away from it. By functoriality the disk map for D_m is F_D∘F_{C_m}=F_D.

For the usual rank-one CFK∞(U) over F₂[U,U^{-1}] with zero differential, a U-equivariant chain map preserving absolute Maslov grading is multiplication by a scalar (U lowers grading by two). The nonzero hat map forces this scalar to be one. Therefore the ordinary corresponding grading-preserving self-concordance map at chain level is also identity, and composition gives the same conclusion whenever using this standard functorial chain-level theory. No claim is made about arbitrary involutive refinements or nonstandard decorations.

## 4. Universal rank-two deformation: dot-linearity still collapses the local annulus

Use the standard graded universal sl₂ Frobenius algebra A=Z[h,t][X]/(X²−hX−t), with q(1)=1, q(X)=−1, q(h)=−2, q(t)=−4 on the unknot complex. The unknot has a single homological term A. Standard dotted-cobordism functoriality allows a dot to slide across the connected annulus, so its degree-zero map commutes with X and is Z[h,t]-linear, hence A-linear. This uses the ordinary universal rank-two theory, not an assumed generalization to y-ification. Its value on 1 must have quantum degree 1; the only elements of that degree in the free basis 1,X over Z[h,t] are the integer multiples of 1. Accordingly the map is multiplication by an integer c. Specialization h=t=0 is the ordinary Khovanov local-annulus map, known to be ±id by Hayden–Sundberg. Therefore c=±1 in the universal deformation already. Lee specialization likewise gives ±id. This proves the same blindness of the standard graded universal map, provided the stated standard dot-slide functoriality, rather than extrapolating from equal object isomorphism types.

## 5. Boundary for an actual century conjecture

Any completeness conjecture for these ordinary map systems and fixed-boundary smooth surfaces must quotient local knotting or add genuine exterior-sensitive input; the Alexander module shows precisely what they miss in this family. The theorem does not assert that local knotting preserves a ribbon presentation or that two surfaces with homeomorphic exteriors are indistinguishable; it does not constrain maps enriched by exterior information, involutions not determined by these ordinary maps, or arbitrary gauge theories. No new major conjecture follows by simply enhancing the static invariants from the last round to the specified ordinary cobordism maps.

Literature firewall: the local-Khovanov-map fact is prior and explicitly credited. See Khovanov's [universal rank-two Frobenius systems](https://arxiv.org/abs/math/0411447), [2026 spun-complement triangulations](https://arxiv.org/abs/2607.05923), and [2025–26 Khovanov/singular-instanton cobordism map comparisons](https://arxiv.org/abs/2510.09399) for adjacent work. We do not rely on a recent preprint as a load-bearing new theorem. Our contribution is the combined explicit infinite-fiber fixed-boundary construction and exact module calculation using those established standard map properties. Priority of this synthesis is not certified. No new independent SSS nomination.
