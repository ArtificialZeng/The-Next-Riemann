# Effective central automorphism test and sharp Frobenius shear boundary

We keep the precise difference between global center automorphism and the relative Azumaya isomorphism proved in [azumaya-cotangent.md](azumaya-cotangent.md). The following positive statements concern fixed rational Weyl endomorphisms, not an asserted new general Kontsevich correspondence.

## 1. Any endomorphism preserves the center in characteristic p

Over an algebraically closed field of characteristic p let A=A_n(k), Z its center, as in the companion proof. For any unital k-algebra endomorphism Φ of A and every maximal central ideal m of the target, compose Φ with A→A/mA≅M_{p^n}(k). This is a representation on a p^n-dimensional vector space. Every finite-dimensional simple A-module has dimension p^n: by Schur's lemma the center acts by scalars on the simple module, and it is then a simple module over the full matrix fiber. A composition series therefore shows that our representation of dimension p^n is simple. Hence every central element of the source acts by scalars in every target fiber. Its image commutes modulo every mA with all target generators; each commutator therefore vanishes globally because A is finite free over the polynomial center and the intersection of all geometric maximal ideals is zero. Thus Φ preserves Z. Over arbitrary k the same follows by extension to algebraic closure and PBW descent.

Exactly as in the companion proof, the induced relative map f^*A→A is an Azumaya isomorphism for every such Φ, where f^* is its central algebra map. In particular Φ is an automorphism **if and only if** the central map is a polynomial automorphism: one direction is functorial; for the reverse use the relative isomorphism and base-change along the central inverse. This is a global condition, rather than a condition on individual central fibers.

## 2. Exact degree equality and inverse bound

Write deg_B Φ=max over the 2n generator images of their total PBW Bernstein degree. For each image P, the leading Bernstein symbol of P^p is the p-th power of the leading symbol (associated graded is a polynomial domain), so deg_B(P^p)=p deg_B(P). Since a polynomial in X_i,Y_i has Bernstein degree exactly p times its ordinary central total degree, the resulting central map has
$$ \deg f=\deg_B\Phi $$
over every characteristic-p field. No "large-p approximation" is needed. This also holds for its inverse if one exists.

For a polynomial automorphism of affine m-space of degree at most d, its inverse has degree at most d^{m−1}. Here is the standard geometric bound. Extend to an algebraic closure. Take a generic affine line in the output with direction avoiding the top homogeneous zero sets of the inverse coordinate polynomials. Its inverse image is a curve parametrized by these inverse polynomials on the line; the maximal degree e of those polynomials equals the projective curve degree, since the parametrization is generically one-to-one and intersection with a generic affine linear functional is a degree-e polynomial in the line parameter with e roots counted with multiplicity. The curve is the affine common zero set of m−1 equations obtained by imposing the line's independent affine equations on the forward map. Projective/affine Bézout bounds its degree by d^{m−1}, whether or not extra components occur at infinity. Thus in the Weyl algebra, every characteristic-p automorphism of Bernstein degree d has inverse generator degrees ≤d^{2n−1} by the central equality.

The same inverse-degree bound in characteristic zero over Q follows by spreading an automorphism and its inverse over Z[1/M] and reducing at primes outside their denominators and finitely many leading coefficient divisibilities. The degrees are unchanged, and the characteristic-p bound just proved applies. This is a rational-coefficient statement.

## 3. A finite, effective large-prime certificate for rational Weyl automorphisms

**Theorem.** Fix a unital Q-algebra endomorphism Φ:A_n(Q)→A_n(Q) of degree d, with coefficients in R=Z[1/M]. Put D=d^{2n−1}. The following are equivalent:
1. Φ is an automorphism.
2. Its mod-p central maps are polynomial automorphisms for infinitely many good primes.
3. Its mod-p central map is a polynomial automorphism for one good prime p larger than the explicit finite coefficient-minor bound below.

For 1⇒2, spread the inverse as well, or use ordinary denominator clearing. For 2⇒1, at every prime in question the Weyl reduction is an automorphism by §1, hence its inverse generator images have degree ≤D by §2. Let W_D be the finite-dimensional Q-vector space with PBW monomials of degree≤D, let W_{dD} be the corresponding target space. The linear map Φ:W_D→W_{dD} is represented by an explicit finite matrix using PBW multiplication; this is a *linear* map in the unknown inverse coefficients, not a nonlinear search over all polynomial maps. For each target generator z form the augmented matrix of Φ(g)=z, clearing denominators by a common integer whose prime factors are excluded as bad primes. Solvability modulo infinitely many primes implies solvability over Q: if inconsistent then some nonzero augmented minor of order rank(matrix)+1 stays nonzero mod all but finitely many primes, whereas all larger minors of the coefficient matrix are zero. Therefore every generator belongs to the image of Φ. Surjectivity and simplicity of A_n(Q) prove automorphism.

For an explicit bound let H≥1 be maximum absolute integer entry among the cleared coefficient and augmented matrices, and q≥1 an integer at least the maximal possible order of any of their square minors (e.g. maximum of all row and column counts). Every minor has absolute value ≤(√q H)^q by Hadamard's inequality. For any good prime
$$ p>(\sqrt q H)^q $$
all nonzero rational rank-witness minors stay nonzero mod p, and all zero minors remain zero. A single central automorphism at such a prime therefore gives soluble inverse linear systems over Q, which proves 3⇒1. Conversely if Φ is an automorphism, its inverse is already degree≤D, so those systems have equal coefficient and augmented rank over Q and hence mod every good prime above the bound. This yields surjective Φ_p. Weyl algebras here are noetherian (finite over their center); a surjective endomorphism of a noetherian ring is injective by stabilization of the ascending kernels of its powers. Hence the central map is an automorphism there. This proves the equivalences and the all-sufficiently-large-primes statement.

No assumption on a uniform projective compactness of arbitrary coefficients or on cancellation of Azumaya modules is needed. This theorem does not solve low-rank Dixmier: it requires the actual global central polynomial automorphism, not Poisson compatibility or fiberwise isomorphism. It gives a quantitative cross-characteristic test using finite information depending on the full coefficients and inverse-degree bound. It is a refinement of the classical characteristic-p degree method; no claim that the basic inverse bound or reduction strategy is new.

## 4. Exact positive all-degree shear calibration

Let n=1 over a perfect field k of characteristic p; write x,∂, X=x^p,Y=∂^p. For any polynomial g(x), the triangular Weyl map x↦x, ∂↦∂+g(x) is an automorphism, inverse using −g. Its central map is
$$ X\mapsto X,\qquad Y\mapsto Y+g(x)^p+g^{(p-1)}(x). $$
The last terms lie in k[X]. To prove the identity, put T=∂+g. T^p−∂^p has order<p and commutes with x because [T,x]=1 gives [T^p,x]=pT^{p−1}=0; the commutator PBW coefficients then force every positive order coefficient to vanish. It is consequently a polynomial in x. Its value acting on 1 is T^p(1), since ∂^p(1)=0.

For clarity, the exact differential Bell formula follows from the recurrence B_{m+1}=B_m'+gB_m, B_0=1:
$$ B_m=\sum_{\sum j a_j=m}\frac{m!}{\prod_j a_j!\,(j!)^{a_j}}\prod_j (g^{(j-1)})^{a_j}. $$
One may derive it in a universal characteristic-zero differential polynomial ring using the exponential generating series exp(∑_{j≥1}g^{(j−1)}t^j/j!), then observe all coefficients are integers (set partitions by block sizes) and specialize. At m=p only the partition into p singleton blocks and the partition into one p-block can have denominator divisible by p; both coefficients equal one, all other coefficients are multiples of p. Thus T^p(1)=g^p+g^{(p−1)} as asserted.

Write g(x)=∑ a_m x^m. The derivative term is nonzero only when m≡p−1 mod p, since the falling product of p−1 consecutive residues otherwise includes zero; in that case its coefficient is −a_m by Wilson's identity and power x^{m−p+1}=X^{(m−p+1)/p}. Therefore the central shear polynomial is exactly
$$ S_p(g)(X)=\sum_m a_m^p X^m-\sum_{m\equiv p-1\, (p)} a_m X^{(m-p+1)/p}. $$
The correction degree is strictly below m, and for deg g<p−1 it vanishes entirely. The map S_p is an additive bijection of k[x] with k[X] over perfect k, preserving degree: choose the p-th root of a prescribed leading coefficient, subtract its full S_p image, and recursively solve lower degree; uniqueness follows from the leading term. Hence **every triangular center shear** has a unique triangular Weyl lift of the same degree, at every prime, not just asymptotically. This is a nondegenerate exact calibration of the quantization interface.

At the sharp moving-degree boundary g=x^{p−1},
$$ (\partial+x^{p-1})^p=Y+X^{p-1}-1. $$
The naive coefficientwise Frobenius shadow of the characteristic-zero shear misses the nonzero −1. Thus fixed-degree compatibility of triangular generators at large p does not extend to arbitrary families with degree p−1. For finite compositions of integral tame elementary coordinate or momentum shears, and linear symplectic generators at odd p, the exact fixed-word Frobenius shadow follows by composing after p exceeds the individual shear degrees plus one. We make no uniform claim for moving words or for wild automorphisms, and do not identify this elementary calibration with the full Belov-Kanel–Kontsevich conjecture.

## 5. Comparator precision

The exact restriction for A₁ over a perfect field is part of [Bavula, 0708.1620 / Glasgow Math. J. 2009](https://arxiv.org/abs/0708.1620) (image of the restriction map is the Jacobian-one central automorphism group; explicit inverse formula). The general inverse-degree mechanism is also classical, see [Bavula math/0512250](https://arxiv.org/abs/math/0512250), and [Belov-Kanel–Kontsevich math/0512171](https://arxiv.org/abs/math/0512171) / Tsuchimoto. Our direct bounded-coefficient single-good-prime test and moving-degree correction are stated as explicit calibrations within that framework, not as independent proof of a group quantization conjecture.
