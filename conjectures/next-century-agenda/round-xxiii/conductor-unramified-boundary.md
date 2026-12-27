# Conductor defects: exact unramified quotient and degeneration limits

**Status:** compact supporting audit of CCNR, not a solution of its simple CM conductor case. Use the notation and marked Gaussian Weil family of rounds XX–XXII; here D=ℓ², ℓ prime, and X=A_{t,D}. Work over C. The conclusions also apply to the marked family containing these points where explicitly indicated.

## 1. Correct finite target of the unramified calculation

Let L=Hdg⁴(X,Z), C=im(CH²(X)→L), b:L→Z the primitive B coefficient, L₀=ker b. Write d=gcd b(C)>0. Since 8ℓ B is algebraic (XXII), d|8ℓ. There is a canonical conductor quotient

    L/(C+L₀) ≅ Z/dZ.

This follows directly from the first isomorphism theorem. The precise obstruction to ANY integral algebraic class with b a unit modulo ℓ is ℓ|d, not merely nonzero [B] in Z⁴=L/C. A mixed integral class might be algebraic even when B alone is not. At odd ℓ the conjugation difference of XXII isolates 2b B, so ℓ|d iff ℓ divides the least pure multiplier n_ℓ. At ℓ=2 the factor 2 cannot be discarded.

By Colliot-Thélène–Voisin [1005.2778v2, Thm 3.7](https://arxiv.org/abs/1005.2778), with standard Tate twists, for any n>0 there is an exact sequence

    0 → H³_nr(X,Z(2))/n → H³_nr(X,μ_n^{⊗2}) → Z⁴(X)[n] → 0,

and the direct limit sequence with Q/Z coefficients. This theorem is classical input (uses the norm-residue theorem); it is not proved here. Set n=8ℓ. The class [B] is n-torsion and maps to the generator of Z/d. Thus the composite from finite unramified cohomology to Z⁴[n] to Z/d is surjective. It is exactly the quotient by the preimage of Z⁴[n]∩(C+L₀)/C. For ℓ=3 a nonzero primary defect has order 3, while ℓ=2 permits orders 2,4,8,16. This does not compute which actually occurs.

Global classes cannot detect this quotient. Since X is a torus with torsion-free H⁴(X,Z), the coefficient exact sequence makes H³(X,Z/n) the reduction of H³(X,Z). The restriction of any global finite-coefficient class to the unramified group factors through the integral-image kernel of the displayed sequence by functoriality of reduction. In particular triples of global degree-one Kummer classes (after identifying roots of unity over C) give no detector at all. One must find genuinely non-global unramified degree-three classes, with residue cancellation not arising from global cohomology, and identify their images modulo L₀. A nonzero unramified cohomology group by itself is insufficient.

## 2. Explicit opposite calibration on the SAME conductor lattice

Re-mark the trace lattice by an integral change of basis giving T=U⊕U, where U exchanges two coordinates. The principal alternating form on horizontal h_i and vertical v_j is T_{ij}. Let σ=(12)(34), and set J₀h_j=v_{σ(j)}/ℓ, J₀v_{σ(j)}=−ℓh_j. Then J₀²=−I, E is J₀-invariant and E(x,J₀x)>0. Scalar i acts by h_j↦v_j/ℓ, v_j↦−ℓh_j; it commutes with J₀ and has the balanced complex signature. With symplectic dual coordinates x_j=u_j,y_j=v_{σ(j)}^* (where u,v on the right denote the old dual basis), this gives the product principally polarized E_ℓ⁴, E_ℓ=C/(Z+ℓ i Z), θ=Σ θ_j and θ_j=x_j∧y_j. The fixed Weil determinant factors on the two pairs:

    (x₁+iℓ y₂)∧(x₂+iℓ y₁)=P₁₂+iℓ Q₁₂,
    P₁₂=x₁x₂+ℓ²y₁y₂, Q₁₂=θ₁−θ₂,
    η=(P₁₂+iℓQ₁₂)(P₃₄+iℓQ₃₄),
    B=P₁₂Q₃₄+Q₁₂P₃₄.

Products mean exterior products. A change of integral trace basis may change the common orientation sign; choose it consistently, which does not affect the unit criterion. These P,Q are divisor classes: P is the real part of (x₁+iℓ y₁)∧(x₂−iℓ y₂); Q is a difference of factor divisors. More concretely φ:E_ℓ²→E_i, φ(z₁,z₂)=z₁+i z₂ is a well-defined surjective homomorphism. On dual one-forms of E_i it gives x₁−ℓ y₂ and ℓ y₁+x₂, so its fiber D⁺=φ⁻¹(0) has class P+ℓ(θ₁+θ₂). Let D⁻=ℓ(θ₁+θ₂) as an effective divisor. D⁺−D⁻=P and each has θ_pair-degree 2ℓ. Q=θ₁−θ₂, each effective summand of degree one. Products across the pairs have θ⁲-degree twice the product of their degrees. Expanding the two terms in B gives eight effective signed terms, each degree 4ℓ; hence

    D_{θ,1}(B) ≤ 32ℓ = 8√2 ||B||_θ.

This is an actual primitive algebraic class with b=1 and linear degree in the same marked conductor domain, for all ℓ including 2,3. It is not on a simple fourfold. The topology, conductor, polarization, and flat Weil class alone cannot force divisibility. In particular the full isogeny-transfer obstruction proved in XXII for the simple fibers must not be applied to this decomposable point: its Hodge lattice is larger.

## 3. Prime-to-ℓ density, without bounded degrees

Let G be the rational unitary group preserving the Weil Hermitian trace form, acting on its connected period domain. The subgroup of rational G congruent to I modulo ℓ in the localized lattice is dense in the connected real group: approximate sufficiently small real skew-Hermitian Lie algebra elements by rational ones whose lattice entries lie in ℓZ_(ℓ) (the rational Lie algebra spans its real form, and arbitrarily fine real approximations with denominators prime to ℓ are dense). The Cayley transform (I−S)(I+S)^{-1} lies in G and is congruent to I; in a real neighborhood it parametrizes the group. Finite products then give density. For such g choose a positive integer N prime to ℓ clearing denominators, and take the holomorphic isogeny f=Ng from the marked product to the corresponding new complex structure gJ₀g^{-1}. It has degree N⁸ and f*θ'=N²θ. Mod ℓ, f* on H⁴ is N⁴I and f_* is N⁴I by transfer. The invariant rational subspace of the marked family spanned by the Weil plane and θ² is preserved by G; f_*B consequently has unit b modulo ℓ. The signed degree cost is at most 32ℓ N⁴. These actual product-isogenous CM points with good integral coefficient are analytically dense in the marked domain. All are nonsimple.

Bounded N yields only finitely many target isomorphism classes by the finite possibilities for a kernel of bounded degree. The above degree estimates are not uniform across the dense orbit. Relative Chow loci for a fixed integral flat class and degree bound are closed; countably many such loci may be dense without covering the period domain. Thus density of algebraic certificates alone does not allow fixed-mass integral-current transfer to the simple target, and is not an argument proving CCNR.

## 4. A degeneration with the same monodromy cone

In each two-factor pair re-mark the second elliptic factor by a₂'=−b₂,b₂'=a₂ (symplectic convention). Scalar i acts on horizontal and vertical homology respectively by blocks P=[[0,ℓ],[−1/ℓ,0]], Q=P^{-T}=[[0,1/ℓ],[−ℓ,0]]. For period matrix Ω in Siegel coordinates (columns I, Ω), K-equivariance is PΩ=ΩQ. Solving this linear system with Ω symmetric gives the family

    Ω = [[ℓ² z₁, 0, ℓ² w, v],
         [0,z₁,−v,w],
         [ℓ² w,−v,ℓ² z₂,0],
         [v,w,0,z₂]].

For Im z_i sufficiently large and fixed bounded w,v, Im Ω is positive definite. Shifts z_i↦z_i+1 have monodromy shears whose upper-right symmetric blocks are diag(ℓ²,1,0,0) and diag(0,0,ℓ²,1), independently of w,v. Each has rank two, the sum rank four. These supply the same standard full toric two-parameter cone whether w=v=0 or generic constants. At w=v=0 elliptic pairs are related by the conjugate K action. In the original symplectic factor coordinates the periods of each pair are τ₁=ℓ²z, τ₂=−1/z. The integral homomorphism ℓI₀ between the elliptic factors has lattice matrix ℓ[[0,−ℓ],[1/ℓ,0]] (I₀ is the rational K interchange in these coordinates). With the sum homomorphism to the second factor, pullback of its point divisor has class ℓ²θ₁+θ₂−P₁₂, up to the common consistent sign of P. Thus P and Q are integral divisor classes on every product fiber and the primitive B remains algebraic all along this toric degeneration. Equivalently their type (1,1) follows directly from the balanced K determinant on each pair and the Lefschetz (1,1) theorem; no numerical degree estimate on these varying fibers is needed here.

The four complex coordinates z₁,z₂,w,v parametrize an open period domain; simplicity holds outside a countable union of proper analytic loci (a proper abelian subvariety corresponds to a rational invariant subspace; each locus is proper because simple points exist in the connected domain). Generic choices of w,v and generic z_i therefore produce simple fibers with precisely the same monodromy cone. This does NOT compute the b coefficient for a simple fiber. It shows no obstruction depending ONLY on this monodromy cone and fixed lattice can forbid unit b throughout the family. A genuinely cycle-sensitive degeneration argument may use more data.

## 5. Why the current curve matroid theorem cannot simply be imported

[Engel–de Gaay Fortman–Schreieder, 2507.15704v4](https://arxiv.org/abs/2507.15704v4) (corrected 1 December 2026) reports the even-minimal-curve theorem on very general ppav via multivariable Mumford constructions and rank-one monodromy. Its claims are not a load-bearing lemma here. There are two exact structural obstacles to transplanting this method unchanged:

* After marking the K-action (or finite base change), every unipotent monodromy and its logarithm commute with i. Hence rank_Q N=2 rank_K N, even. Nonzero rank-one rational monodromy cannot occur in this domain. The two rays computed above show the first allowed rank is actually attained.
* On the simple CM fibers of XX–XXII, every rational divisor is spanned over a splitting field by the paired eigenforms u_j∧v_j. Both Weil determinant generators span forms containing all first or all second eigen-coordinates (the pure determinant and its conjugate). Each paired divisor wedges to zero with either. Thus D∧B=0 for EVERY divisor D, not merely θ. Reducing a surface to a curve by hyperplane intersection loses the exceptional coefficient. The minimal-curve parity obstruction is not a proof of its divisibility.

As a result, the actual unresolved conductor quotient is genuinely algebraic/cycle-sensitive. It may be attacked by non-global unramified symbols with explicit residues, new rank-two degeneration machinery, or integral correspondences that are not isogeny transfers. This audit finds neither ℓ|d nor an intrinsic unit-b curve/surface on the simple X. It closes off the elementary shortcut, not CCNR. The six provisional flagships are unchanged.
