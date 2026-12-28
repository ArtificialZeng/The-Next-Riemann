# Exact mixed-characteristic Weyl cotangent atlas: local Azumaya isomorphism without global invertibility

**Primary research corridor of XLVI.** The global Jacobian and Dixmier targets in dimensions/ranks ≥3 are no longer viable open pillars; we verify the explicit 2026 Keller counterexample and its Weyl lift below. The proof of the mixed-characteristic boundary is independent of new 2026 quantization conjectures.

## 1. Definitions and day-one counterexample verification

Let R be a commutative domain and A_n(R) the Weyl algebra on commuting x_1,…,x_n, commuting ∂_1,…,∂_n, with [∂_i,x_j]=δ_ij. Its PBW basis uses x^α∂^β. The Bernstein filtration counts total x and ∂ degree; the order filtration counts only ∂ degree. A Keller map F=(F_1,…,F_n)∈R[x]^n has invertible Jacobian matrix J_F (determinant a unit). It need not be invertible as a polynomial map.

Credit the following map to Levent Alpöge, July 2026, with Akhil Mathew/Claude Fable provenance as reported by the [independent Isabelle/HOL formalization](https://isa-afp.org/entries/Jacobian_Counterexample.html); see also [van den Essen 2609.17795](https://arxiv.org/abs/2609.17795). We reproduce its decisive properties by an independent elementary calculation over Z[1/2], not by relying on a purported solution announcement.

Write s=1+xy, B=s²z+y²(1+3s), and
$$ F=(a,b,c)=(sB,\ y+3xB,\ 2x-3x^2y-x^3z). $$
On the dense open x s≠0 put t=s/x=1/x+y. Then
$$
b=y+3a/t,\qquad c=2/t-y/t^2-a/t^3=2/t-b/t^2+2a/t^3.
$$
For the expression for c, substitute z=a/s³−y²(1+3s)/s² and xy=s−1, then simplify. Conversely
$$
y=b-3a/t,\quad x=t/(t^2-bt+3a),\quad s=tx,\quad
z=(a-y^2s(1+3s))/s^3 .
$$
Thus the change of variables (x,y,z)→(t,y,a) has determinant −s³/x², using t_x=−1/x² and a_z=s³. The change (t,y,a)→(t,b,a) has determinant one. At fixed a,b,
$$ c_t=-2(t^2-bt+3a)/t^4=-2/(xt^3), $$
so the determinant of (a,b,c) with respect to (t,b,a) is −c_t=2/(xt³). Multiplying gives −2s³/(x³t³)=−2. Since the original determinant is polynomial, this identity holds globally over any field of characteristic not two. Direct substitution gives
$$ F(0,0,-1/4)=F(1,-3/2,13/2)=F(-1,3/2,13/2)=(-1/4,0,0). $$
The three x coordinates remain distinct in every odd characteristic, so this is a noninjective Keller map not only over Q or C but over every F_p with p odd. Identity padding extends to all dimensions ≥3.

**Exact generic degree.** The formulas yield
$$ ct^3-2t^2+bt-2a=0. $$
For any field k of characteristic ≠2, a,b,c are algebraically independent by the invertible Jacobian: the differential map has rank three and a polynomial relation would imply algebraic dependence of the differentials over a perfect base; over arbitrary k extend to its algebraic closure. The displayed cubic is irreducible in k[a,b,c,t] because it is linear in a with unit leading coefficient −2; it is primitive as a polynomial in t over k[a,b,c] (the coefficient −2 of t² is a unit). Gauss' lemma gives irreducibility over k(a,b,c). Its t derivative is not identically zero, including in characteristic three, because the coefficient b is an independent variable. The inverse rational expressions above then give
$$ [k(x,y,z):k(a,b,c)]=3 $$
separably, for every characteristic ≠2. This sharper generic-degree calculation is useful in quantization: the obstruction is not merely isolated noninjective points, nor an inseparable large-degree artifact.

## 2. Exact cotangent lift to Weyl endomorphisms

Let C=(J_F)^{-1}, entries C_{ij} with x-index i, output-index j. Put D_j=∑_i C_{ij}(x)∂_i and define
$$ \Phi_F(x_j)=F_j(x),\qquad \Phi_F(\partial_j)=D_j. $$
The universal commutation relations are preserved. Indeed [D_j,F_k]=δ_jk by C=J_F^{-1}; [D_j,D_k] is a first-order derivation with coefficient vector annihilating each F_l, hence zero by invertibility of J_F. Coordinate images commute. Thus Φ_F is a unital homomorphism over R. This construction includes noninvertible Keller maps and does not assume the Jacobian conjecture.

In characteristic zero its centralizer obstruction is exact. If a differential operator P of ∂-order m commutes with every F_j, its principal symbol p_m(x,ξ) satisfies (J_F·∂_ξ p_m)_j=0, by taking the highest order terms of the commutators. Since J_F is invertible, p_m is independent of ξ; if m>0 this contradicts its homogeneous degree m. Thus the centralizer of F_1,…,F_n is exactly k[x]. The same holds for the original x_i. If Φ_F were an automorphism it would carry one entire centralizer onto the other, implying k[F]=k[x] and hence polynomial invertibility of F. Conversely a polynomial automorphism has the inverse cotangent lift by the chain rule. Consequently Φ_F is an automorphism precisely when F is one in characteristic zero. For the explicit rank-three F above, the Weyl algebra simplicity in characteristic zero makes Φ_F injective but not surjective. All higher-rank identity paddings are also counterexamples. Thus no SSS+ proposal can treat the unrestricted Jacobian or Dixmier statement as still open.

## 3. Exact Frobenius center formula at EVERY good prime

Let k be a field of characteristic p>0, with perfect/ algebraically closed base extension if needed. The center of A_n(k) is k[X_i,Y_i] with X_i=x_i^p,Y_i=∂_i^p. This follows directly from PBW and the commutators with the generators: coefficients of any monomial not having exponents divisible by p must vanish. The algebra is free of rank p^{2n} over its center and Azumaya of degree p^n. Over an algebraically closed field its fibers are full matrix algebras: at central values x_i^p=α_i,∂_i^p=β_i translate by chosen p-th roots to zero, act by multiplication and differentiation on k[z_1,…,z_n]/(z_i^p); in each variable the lowering/raising operators generate all matrix units (the derivative times coordinate acts by distinct residues 0,…,p−1, giving the diagonal projections by interpolation). The tensor product has dimension p^n and the PBW dimensions coincide. This gives the Azumaya property (or use the defining fiber criterion for finite free algebras).

**Theorem 1 (exact cotangent center).** For the lift in §2, reduction modulo p induces precisely the Frobenius-coefficient cotangent map
$$
X_j\mapsto F_j^{(p)}(X),\qquad
Y_j\mapsto\sum_i C_{ij}^{(p)}(X)Y_i,
$$
where the superscript raises coefficients to p-th powers, not the displayed variables X. There are NO lower-order corrections for this particular cotangent lift.

Proof. The first identity follows from commutativity of coordinates. Regard D_j as an operator on k[x]. In characteristic p the p-th iterate of a derivation is a derivation, by the iterated Leibniz formula and cancellation of intermediate binomial coefficients. Its iterate D_j^p annihilates every F_l because D_j F_l is constant. Invertibility of the Jacobian then forces the iterated derivation to vanish on k[x].

In the Weyl algebra, the principal order-p symbol of D_j^p is ∑ C_{ij}(x)^p ξ_i^p by the commutative associated graded algebra and the characteristic-p binomial identity. Thus
$$ D_j^p-\sum_i C_{ij}(x)^p\partial_i^p $$
has order strictly less than p and acts as zero on the polynomial module (each ∂_i^p is zero there). An operator ∑_{|α|<p}a_α(x)∂^α of this order which acts as zero must be zero in the Weyl algebra: apply it first to 1, killing a_0, then inductively to each monomial x^β of total degree m<p; higher derivative orders vanish, lower coefficients are already zero, and the only order-m contribution is a_β β!, nonzero factorial in k. This proves the exact identity and center formula. □

It is the cotangent lift of the base map F^{(p)}, preserving the canonical symplectic two-form (write the tautological covector one-form ΣY_i dX_i and use C=J_F⁻¹) and étale: its block Jacobian has determinants det J_F and det J_F⁻¹, product one. For the explicit rank-three map over F_p, the fixed central map has generic degree **exactly three at every odd prime**, because the transformed Y coordinates are algebraically independent over k(X) and are obtained by invertible linear transformation over that field. The function-field extension over k(F(X),Y') is just the base extension of the separable cubic by independent transcendental variables. It has the same generic degree as F. In particular it is not a symplectic automorphism.

## 4. Every fiber is an isomorphism, including the complete pulled-back Azumaya algebra

Let f^*:Z→Z denote this central homomorphism, Z=k[X,Y]. Any center-preserving Φ defines
$$ A_n(k)\otimes_{Z,f^*}Z\longrightarrow A_n(k),\qquad a\otimes z\mapsto\Phi(a)z . $$
Both sides are Azumaya over Z with the same matrix degree p^n. On every geometric closed fiber the map is a unital homomorphism of full M_{p^n} algebras, hence an isomorphism by simplicity and equality of dimensions. The underlying finite free module map is therefore invertible: its determinant has no zero on geometric points, so it is a unit. Over a general field use faithful base change to the algebraic closure. Thus the full pulled-back Azumaya algebra, not merely its Brauer class or a pointwise matrix rank, is isomorphic to the original A_n.

For the degree-three example we have simultaneously, at **every odd prime**:

- fixed finite PBW degree of the original lift (the polynomial inverse **Jacobian matrix** is not a polynomial inverse map);
- étale symplectic center of generic separable degree three;
- exact Brauer pullback preservation, even an Azumaya algebra isomorphism after the central base change;
- unital isomorphisms on every p^n-dimensional simple fiber;
- lifts modulo every p^r, not only p², since the original Weyl formulas live over Z[1/2].

Yet the global central map is noninvertible, and characteristic-zero Weyl endomorphism is not an automorphism. The joint information insufficiency is sharp: local matrix freeness, Poisson center, all Witt lifts, bounded degree and even a full relative Azumaya isomorphism do not suffice for global automorphism. There is no appeal to unproved 2026 claims here. One must retain global central invertibility (or a separately proved sufficient global condition), not replace it by arithmetic first-order compatibility or fiberwise equivalence.

## 5. Scope and gate

This is a two-object countermodel within actual fixed-degree mixed-characteristic algebra, not a syntactic analogy. It does not decide remaining low-rank JC/DC or the group automorphism quantization correspondence. It refutes a natural broad lift-implies-invertible architecture outright and eliminates unrestricted JC/DC as open pillars; stable equivalence was already a warning even before the explicit counterexample. See the companion [effective-center-calibration.md](effective-center-calibration.md) for the precise positive global criterion and sharp shear calibration.
