# Which known integral-Hodge obstructions can see the conductor class?

A remaining danger is to confuse the exact isogeny-transfer barrier with an obstruction to all intrinsic algebraic cycles. This audit eliminates several tempting shortcuts and specifies the presently uncomputed algebraic invariant.

## 1. Ordinary primary operations vanish at every prime

For the underlying real torus T^8 of any abelian fourfold A, integral cohomology is the torsion-free exterior algebra on H¹. Mod ℓ it is the exterior algebra over F_ℓ, with the square of each degree-one generator zero also at ℓ=2.

For ℓ=2, Sq¹ on a degree-one generator is its square, hence zero; higher squares vanish by instability. For odd ℓ, positive reduced powers of degree-one generators vanish by instability and Bockstein vanishes because the integral lifts exist. Cartan and multiplicativity then show every positive primary operation vanishes throughout the exterior algebra. Composites and Milnor primitive operations consequently vanish as well. Thus the usual primary mod-ℓ obstruction does not distinguish the primitive exceptional conductor class B from algebraic classes, even in the otherwise delicate ℓ=2,3 cases.

The ordinary complex topological K-theory obstruction is also absent. By Künneth, K^*(T^8) is the exterior algebra over Z on the eight odd K¹(S¹) generators. Normalize the Chern character of each odd generator to the integral degree-one cohomology generator. Its products map to the corresponding exterior monomials; hence the image of ch:K⁰(T^8)→H^even(T^8,Q) is exactly the integral even exterior lattice. In particular select the K⁰ class with Chern character pure degree four −B. It has rank zero and c₁ zero, and c₂=B by ch₂=(c₁²−2c₂)/2. A virtual bundle with rank zero is representable as actual bundle minus a trivial bundle after complementing by a bundle on the compact torus. Thus B is a topological second Chern class; no algebraic vector bundle is produced by this argument.

Likewise the usual complex cobordism image test is vacuous here: the stable suspension spectrum of T^8 with disjoint basepoint splits into the wedge of spheres indexed by subsets (the split based circle suspension spectrum has S⁰ and S¹, use smash products). The map MU→HZ sends the degree-zero unit to the integral unit. For a class in H⁴, its coordinates on the 4-sphere summands therefore lift individually to MU⁴. So every integral middle class has a topological cobordism lift. The argument does **not** show that the lifts have algebraic origins or that every more sophisticated generalized cohomology obstruction vanishes.

These observations place the Atiyah–Hirzebruch/Totaro topological tests on the correct side of the boundary. A counterexample in this torus family must use more than those primary operations, ordinary topological K-theory and the bare MU image obstruction.

## 2. Why the recent matroid obstruction does not decide this family

The corrected December 1 version of [Engel–de Gaay Fortman–Schreieder, arXiv:2507.15704v4](https://arxiv.org/html/2507.15704v4) studies the minimal curve class and even-multiple obstructions on very general ppav through multivariable degenerations and matroid formality. Its very-general assertion is not a statement about every point in each proper Shimura locus or the countable explicit conductor CM sequence. A very general conclusion cannot simply be specialized to a particular simple CM point, where the Hodge classes and algebraic cycles may jump. The paper explicitly revised a prior proof gap; we cite v4 only and do not independently certify its full theorem. Furthermore the exceptional middle class satisfies θ∧B=0. Consequently a reduction of the obstruction by multiplying a middle class to a curve class does not detect B at all. A genuinely new family-level mod-ℓ obstruction to the exceptional primitive class would have to be found.

Other recent qualitative results: [Markman 2502.03415](https://arxiv.org/abs/2502.03415), [Floccari–Fu 2026](https://arxiv.org/abs/2504.13607), and [van Geemen–Rapagnetta July 2026](https://arxiv.org/abs/2607.18341) employ semiregular sheaves, OG6 motives or pullback of Chern classes from hyperkähler sixfolds. Their rational or up-to-isogeny statements do not automatically give an integral class with unit B coefficient on the specified nonmaximal-order lattice. The [conductor saturation theorem](conductor-saturation.md) makes the obstruction to integral push/pull across ℓ-divisible-degree isogenies precise. It does not rule out a direct geometric construction with no such transfer. In particular the last Chern-class approach cannot be dismissed without checking its exact integral lattice and map. [December 2026 order-three automorphism report](https://hexagonmath.org/2612.00468v2) describes index one or three for the degree-four integral algebraic lattice on a very general member of a different Q(√−3) family; this is not a computed index for our Q(i) conductor cusps. No 2026 unverified report is a load-bearing input for our integral theorem.

## 3. Genuine unramified target; not yet computed

For a smooth projective complex variety, [Colliot-Thélène–Voisin, 1005.2778, Duke Math. J. 2012](https://arxiv.org/abs/1005.2778) relate the degree-four integral Hodge defect to third unramified cohomology. Denote Z⁴(A)=Hdg⁴(A,Z)/Alg⁴(A,Z). The precise torsion part fits in the exact sequence
\[
 0\longrightarrow H^3_{nr}(A,\mathbb Z(2))\otimes\mathbb Q/\mathbb Z
 \longrightarrow H^3_{nr}(A,\mathbb Q/\mathbb Z(2))
 \longrightarrow Z^4(A)_{tors}\longrightarrow0.
\]
Thus nonzero unramified classes alone would not prove an integral obstruction; one must exhibit a nonzero class in the quotient and identify its relation to B. A Galois noninvariance obstruction for cycles defined over a smaller number field is also not an obstruction for all cycles over C, where finite arithmetic base extension is allowed. Neither the numerator nor the relevant quotient has been computed for our conductor classes in this round. The exact n_ℓ dichotomy is encouraging because the target ℓ-primary defect is only zero or order ℓ for primes not dividing n₀, but it cannot be decided just by the transfer identities.

**Bottom line:** the improved 8ℓ certificate, all-isogeny ℓ-saturation and full deck/H₁ primitivity constrain construction methods. No valid intrinsic proof of ℓ∣n_ℓ, and no intrinsic b-unit actual surface for ℓ=2,3, was found. A non-isogeny-transferred effective-cycle construction or a coniveau/algebraic-cobordism calculation detecting this quotient is the missing step.
