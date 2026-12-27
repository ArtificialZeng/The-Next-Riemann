# Unconditional rank geometry: all fields, coefficients and local models

The following proves the full law, including its uniform and constructible content, for two infinite group families. It does not merely check individual fixed matrices. The group-ring localization and Følner ideas are classical; the explicit combination as an all-coefficient scheme calibration is the contribution of this phase.

## 1. Scalar rank localization lemma

Suppose G has finite two-sided Følner windows (for each finite K⊂G and η>0 there is a finite nonempty W with |KW\W|+|WK\W|≤η|W|), and kG is a domain for every field k. Fix finite support F. Write a=Σ_{g∈F} a_g g with at least one a_g≠0. We prove that the ranks of such a are uniformly close to 1 in the two observation types.

### 1.1 Finite permutations, every field simultaneously

Choose W so that the interior J={w∈W:F^{-1}w⊂W} has |J|≥(1−η)|W|. For a finite local permutation model declare x good if the labelled points σ(w)x (w∈W) are distinct and all the local action identities

    σ(g) σ(g^{-1}w)x=σ(w)x   (g∈F, w∈J)

hold. For off-support coefficients one can simply use the full F. The finite-word defect and a union bound give a bad fraction b≤C(F,W) ε once the tested radius contains these words and inverses. The collision bound is as in Reduction C. This uses no probabilistic independence of the errors.

Let V=ker a(σ)⊂k^Ω. On each good window W_x={σ(w)x:w∈W}, the coordinate projection of V satisfies the |J| local equations whose row w is

    Σ_{g∈F} a_g v(σ(g^{-1}w)x)=0.

There are exactly these terms since σ(g) is bijective and the identity above fixes its inverse image. The rows are linearly independent: a relation among rows, after identifying the coordinates with the abstract group window, is a product of the nonzero a (with its group elements inverted in the row convention) by a group-ring element supported on J. The anti-involution or transpose does not affect the domain property. More explicitly, row w as group-ring coefficient vector is Σ_g a_g g^{-1}w; summing with coefficients c_w yields (Σ_g a_g g^{-1})(Σ_w c_w w), which is zero only if every c_w=0. Thus

    dim proj_{W_x} V ≤ |W|−|J| ≤ η|W|.

We use the linear Shearer inequality: if a collection of coordinate subsets covers each index at least k times, then k dim V≤Σ dim proj_I V. To see it, order the coordinates and expand the projection rank by increments. The increment of a coordinate conditioned on a subset of preceding coordinates is at least the increment conditioned on all preceding coordinates, because a coordinate linear functional independent of a larger set is independent of every smaller set. Sum the increments over all sets and then use the coverage count.

Each site of Ω is covered by good windows at most |W| times, since for each w the map x↦σ(w)x is a permutation. Add singletons, with repetitions, to bring every site's coverage to exactly |W|. The number added is b |Ω||W|, since the total size of good windows is (1−b)|Ω||W|. Apply the inequality and bound the rank on each singleton by 1. It gives

    nullity a(σ)/|Ω| ≤ η(1−b)+b ≤ η+b.                 (1)

All constants depend on F,W alone. The bound is uniform in every field and all nonzero coefficient tuples, including fields of characteristic dividing |Ω|.

### 1.2 The exact regular operator

Let P be the kernel projection of the regular convolution by a over C. By right-translation invariance, the trace of its compression to the coordinate space C^W is |W| τ_G(P). Each column of that compression belongs to the same space of local solutions of the independent |J| row equations. The compression is a positive contraction of rank ≤|W|−|J|. Hence τ_G(P)≤η. Letting η→0 gives zero kernel trace. This proves injectivity directly in this model without the strong Atiyah conjecture.

### 1.3 Exact tracial models near the regular character

For the uniform result in this observation type, suppose by contradiction that there is a sequence of exact tracial models with radius→∞, defect→0, coefficient vectors a^{(i)} of support in F with kernel trace ≥δ>0. Scaling the coefficient vector does not change the kernel. Normalize its Euclidean length to 1. Pass to a subsequence converging in the compact complex unit sphere; its limit a is nonzero.

The moments of (a^{(i)})*a^{(i)} in the given traces converge to those of a*a in the regular trace: every power is a finite sum of fixed group words, exact multiplicativity is used, and the coefficients converge. All spectra lie in the same compact nonnegative interval by the triangle inequality. Any continuous cutoff equal to 1 at zero can be approximated uniformly by polynomials there, so its trace integral converges. Choose cutoffs equal to zero outside progressively smaller neighborhoods of zero; since the regular kernel trace of a is zero by §1.2, their regular integrals tend to zero. This contradicts the uniform δ lower bound on the model kernels. Thus the scalar rank is uniformly close to 1. Exact representations, not small operator-norm multiplicativity defects, are used here.

## 2. Finite elimination atlas for amenable domains

**Theorem.** For any finitely generated G satisfying the hypotheses of §1, if G is sofic then ORSA holds on its entire mixed-characteristic coefficient scheme. In fact the canonical value is rank in the Ore division ring of the group algebra. (The examples in §3 are demonstrably sofic.)

For clarity, we recall the localization step. For a field k, the domain kG is left and right Ore: for any nonzero a,b choose W with |FW|<2|W| for F containing both supports. The subspaces a k[W], b k[W] both have dimension |W| (domain), lie in k[FW], and intersect nontrivially. This is the common-right-multiple condition. Using WF similarly gives common left multiples. The elementary Ore division-ring construction then adjoins fractions by identifying pairs with common multiples; the two Ore conditions and absence of zero divisors make localization injective and every nonzero fraction invertible. We denote the resulting skew field by D_k. In particular any finite list of skew-field elements has a common left and a common right denominator in kG. This is the classical Ore localization, not a conjectural division closure.

### 2.1 Generic certificate

Let Y be any reduced irreducible closed subset of Spec Z[t], with function field L. View the universal matrix over LG. In the division ring D_L, row and column elimination gives invertible matrices P_0,Q_0 with P_0 A Q_0=diag(I_r,0), a rectangular diagonal matrix. Clear a common left denominator of P_0 and a common right denominator of Q_0 to obtain group-ring matrices P,Q such that

    P A Q = D,                D=diag(c_1,...,c_r,0,...,0),
    U P = d I_m,              Q V = e I_n,                         (2)

where U,V are obtained by clearing denominators of P^{-1},Q^{-1}, and c_i,d,e are nonzero elements of LG. The use of both P and Q prevents cancellation-partner omission. It is not a rank obtained by counting the number of blocks of A before elimination.

Only finitely many coefficients of the objects in (2) occur. They are elements of L, hence rational functions on Y. On a nonempty Zariski-open part of Y all denominators are nonzero and, by keeping one nonzero coefficient from each c_i,d,e, these scalar group-ring elements stay nonzero. After any specialization to any field, identities (2) still hold. P and Q are invertible in D_k by the inverse certificates, so the specialized division-ring rank is exactly r. Every such stratum thus has a finite group-ring certificate with finite supports.

### 2.2 Noetherian recursion

Start with the full coefficient scheme, decompose it into finitely many irreducible components, use the generic certificate on a nonempty open of each component, and pass to the closed complements and intersections (assign overlaps by subtracting previously assigned sets). Each new closed remainder is proper in the component. Noetherian induction proves there is a finite constructible stratification with the certificate (2) on every stratum. Equivalently, if some closed subset were not stratifiable, choose a minimal such closed subset; its generic open portions and proper closed remainders would contradict minimality. Works in characteristic p, zero, and including the entire mixed-characteristic axis; no family of independently chosen per-prime certificates has been substituted.

### 2.3 Uniform matrix approximation

On one certificate stratum, use §1 for the fixed supports of every c_i,d,e. In exact tracial models identities (2) hold exactly; in finite permutation models all product errors have normalized rank ≤C ε, for C determined by the sizes and supports of (2). Let ζ denote a common bound for these finitely many scalar rank deficits and errors; ζ→0 as the observation is made accurate, uniformly on the stratum.

By U P=d I_m and Q V=e I_n, normalized rank(P)≥m−(m+1)ζ and rank(Q)≥n−(n+1)ζ (a harmless larger constant absorbs the product errors). Normalized rank(D) differs from r by at most rζ. The dimension loss when multiplying A by P or Q is bounded by the nullity of P or Q: for P it is dim(im A∩ker P), and for Q use codimension of im Q. The same inequalities in finite tracial von Neumann algebras follow from additivity of von Neumann dimension on subspaces and their orthogonal complements; one may equivalently use the polar decomposition of each bounded map. Thus

    |r_o(A)−r| ≤ C_{m,n} ζ

after also adding the rank error in P A Q=D. The estimates are uniform on the stratum, not just at its generic point. Taking the maximum over the finite stratification proves ORSA. Both kernel rank on the exact regular model and finite-cover rank limits give the same stratified division-ring rank.

## 3. Two non-degenerate full-model theorems

### 3.1 Every free abelian group

G=Z^j for any finite j satisfies these hypotheses: kG is a commutative Laurent polynomial domain; boxes are two-sided Følner; the finite quotients (Z/N)^j give arbitrarily accurate local permutation models. The theorem gives the entire antecedent of ORSA and identifies its atlas explicitly by the largest nonzero Laurent-polynomial minor. Expand each minor in Laurent monomials; the finitely many coefficient polynomials define its zero locus over Z. Thus the stratification can here be read off directly from integral minors and their simultaneous reductions, with no case-by-case field assumptions.

### 3.2 The integral Heisenberg group (genuinely noncommutative)

Use triples (i,j,k)∈Z³ with law

    (i,j,k)(i',j',k')=(i+i',j+j',k+k'+ij').

Let a=(1,0,0), b=(0,1,0), c=(0,0,1). Then ab=cba, c central of infinite order. Lexicographic order of (i,j,k) is bi-invariant: adding equal i,j to two triples preserves their first distinct coordinate; when only k differs the added mixed term is equal. For any field k, the product of two finite nonzero sums has a unique largest group term (the product of the two largest terms; bi-invariance makes every other product strictly smaller). Its coefficient is nonzero. Hence kG is a domain in every characteristic.

The boxes W_L={|i|,|j|≤L, |k|≤L²} are two-sided Følner: left or right multiplication by a fixed triple moves i,j by constants and k by O(L), whereas the central length is of order L². The relative boundary is O(1/L) for each fixed support. Reducing the triples mod N gives finite groups of cardinal N³; for every finite ball the quotient map is injective eventually. Thus ORSA holds on this noncommutative group's entire scheme, for arbitrary tracial models and permutation approximations, not just abelian symbols.

An explicit nontrivial rank jump on the two-parameter family

    A(s,t) = [ 1    a
               b    s·ba+t·ab ]

is obtained by eliminating the upper-left 1. Its Schur complement equals ((s−1)+tc)ba, so

    ρ_H(A)=1  iff (s,t)=(1,0), else 2.

On Z² with a,b independent commuting generators the identical word family has

    ρ_Z²(A)=1 iff s+t=1, else 2.

The two degeneracy schemes have different codimension (point versus line), even in characteristic 2. This tests that commutation information is not thrown away. In the Heisenberg quotient modulo N, the central permutation c has N² cycles of length N. If t≠0 the scalar ((s−1)+tc) has kernel dimension precisely N² when ((1−s)/t)^N=1, zero otherwise: on each cyclic orbit the recurrence determines all coordinates from one, and closing the cycle gives the stated condition. For t=0 its rank is 0 if s=1 and full otherwise. Consequently the normalized rank of A is 2−1/N at the nontrivial exceptional points in a finite quotient, 2 elsewhere, and 1 at (1,0). This formula holds also when the characteristic divides N (no diagonalization was used).

A third useful explicit calibration is the 3×3 commutator pencil

    M(z) = [ 1   0     b
             0   1     a
             a  −b    z·ba ].

Its Schur complement is (z+1−c)ba in H, and z·ba in Z². On H its infinite rank is 3 for all z; the finite H_N rank is 3−1/N when (z+1)^N=1, and 3 otherwise. On Z² the corresponding rank is 2 at z=0 and 3 elsewhere. The exact finite scripts check these formulas over several prime-characteristic fields, including characteristics dividing the orders of the finite quotient groups. The analytical proofs apply without those size bounds.
