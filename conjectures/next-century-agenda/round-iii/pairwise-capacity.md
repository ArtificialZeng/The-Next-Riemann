# Original — Pairwise Capacity Universality

**Origin: Original (new proposed reduction principle; priority not certified). Screening: speculative S*, SSS-track.** The conjecture is about the expressive power of finite pairwise zero-error communication, not about whether a particular numerical constant is transcendental. It has an explicit obstruction and a surprising unconditional arithmetic benchmark.

## 1. Statement

For finite alphabet A and reflexive r-ary relation R⊂A^r (r≥2, all constant tuples included), let a_n(R) be the maximum size of S⊂A^n for which R^{×n}∩S^r equals the diagonal on S, with coordinatewise powers; let C(R)=sup_n a_n(R)^(1/n). See [Round II's relational law](../sss-frontier/finite-relational-law.md) for the reduction to monomial tensor subrank, cap-sets and ordinary graph Shannon capacity. For a finite nonempty simple undirected graph G, Θ(G)=sup_n α(G^{⊠n})^(1/n), with ⊠ denoting strong graph product.

**Conjecture (effective pairwise universality).** There exists a total computable map R→(G,k), where G is such a graph and k≥1 is an integer, satisfying

$$
\boxed{\Theta(G)=C(R)^k.}
$$

The integer block exponent is essential: since every nonempty graph has capacity either 1 (complete graph) or at least 2, a literal equality for arbitrary R is false. For example the W tensor's asymptotic monomial subrank is 2^{h₂(1/3)} in (1,2), and is realized by a reflexive ternary relation. This is a capacity-level reduction, not an equality of finite-length counts, not a claim that an r-body relation is its 2-section, nor an identification of arbitrary ordinary nonmonomial tensor subrank with graph capacity.

If established, effective approximability of ordinary graph capacity and of general finite relational capacity become equivalent: the converse is the immediate r=2 embedding of a graph with loops, and the forward direction evaluates the computable positive k-th root. All cap-set exponents and asymptotic monomial tensor subranks then reduce to pairwise zero-error capacities. The theorem below shows that this would also prove the existence of transcendental **ordinary graph** Shannon capacities, even without Schanuel. The conjecture would thus make information-theoretic pairwise coding a universal representation of multiway relational growth. A proof that graph capacities are all algebraic, or a robust capacity invariant separating the two classes even after taking integer powers, would disprove it.

## 2. An exact family of multiway capacities (unconditional)

For positive integers a,b,u,v, use disjoint basis blocks on all three legs to define the 3-tensor

$$
T_{a,b;u,v}=(D_u\boxtimes E_a^{13})\oplus(D_v\boxtimes E_b^{23}),
$$

where D_d=∑_{i=1}^d e_i⊗e_i⊗e_i, E_a^{13}=∑_{i=1}^a e_i⊗f_0⊗e_i and E_b^{23}=∑_{j=1}^b g_0⊗e_j⊗e_j; f_0 and g_0 are fixed basis vectors on the remaining leg. All displayed coefficients are 1. Here the tensor product regroups the three respective factors.

**Proposition 1.** Over every field, the ordinary and basis-monomial subranks of the n-th tensor power coincide and are

$$
Q(T_{a,b;u,v}^{\boxtimes n})=Q_M(T_{a,b;u,v}^{\boxtimes n})=\sum_{j=0}^n\binom{n}{j}u^jv^{n-j}\min(a^j,b^{n-j}).
$$

**Proof.** Distribute the direct sum across each tensor power. A binary block mask with j first blocks yields D_{u^jv^{n-j}} times a star tensor with support (i,l,(i,l)) where 1≤i≤a^j and 1≤l≤b^{n-j}. Its monomial matching picks min(a^j,b^{n-j}) distinct i and l and only the corresponding third indices. This is induced; each remaining allowed triple is one of the picked edges. The diagonal copies give the factor u^jv^{n-j}. For an upper bound, slice on the smaller of legs one and two, giving at most u^jv^{n-j}min(a^j,b^{n-j}) slices. Monomial restrictions to diagonals in disjoint blocks combine because the masks are disjoint on every leg; the slice decompositions combine by concatenation. Slice rank is monotone under local linear maps and the diagonal tensor D_s has slice rank s. The latter fact follows, for example, by annihilating the first-leg slices with a vector having at least s−r_1 nonzero coordinates (choose all free coordinates nonzero in a linear nullspace), then comparing the rank of the resulting diagonal matrix with the r_2+r_3 remaining matrix rank-one terms. Consequently the lower and upper bounds agree. QED.

This is also the exact finite count for a ternary reflexive relation on the edge alphabet E=supp T: a tuple (e_1,e_2,e_3) is in R iff the triple formed from the first vertex of e_1, second of e_2 and third of e_3 lies in E. Each codeword of E^n represents an edge in supp(T^n). Distinct selected edges cannot share a projected vertex (otherwise one can substitute a distinct edge into a diagonal tuple); and any additional edge among the selected vertex sets would give a nonconstant R^{×n} tuple. Conversely induced matching means no such tuple is possible. Thus Proposition 1 computes C(R) as well as asymptotic ordinary and monomial subrank for this family.

Let h(p)=−p ln p−(1−p)ln(1−p), using natural logs and 0 ln0=0. From binomial type estimates (maximum summand and at most n+1 terms), the limiting root has log

$$
\max_{0\le p\le1}\{h(p)+p\ln u+(1-p)\ln v+\min(p\ln a,(1-p)\ln b)\}.
$$

Take a=7,b=11, p=ln 11/ln 77, q=1−p. The two affine terms meet at p, and the one-sided derivatives of the objective there are ln(7(u/v)q/p) and ln((u/v)q/(11p)). For every 1≤u/v≤3 these have strictly opposite signs (1/2<q/p<1 by integer power comparisons). Concavity gives the unique maximizer at p. With C_0 the u=v=1 capacity, C(u,v)=v C_0 (u/v)^p. The number p is irrational by prime factorization.

## 3. Infinitely many transcendental capacities (unconditional)

Let P_i be the increasing primes greater than 11, take u_i=P_i,v_i=P_i−1, and let r_i=u_i/v_i. Then

$$
C_i=(P_i-1)C_0 r_i^p.
$$

The positive rationals 77,r_1,r_2,… are multiplicatively independent: in any finite relation the largest prime P_j among the participating r_j occurs in its numerator but not in the other participating numerators or smaller denominators; descend, then remove 77. Suppose three distinct capacities C_i,C_j,C_k were all algebraic. Their ratios, with rational factors removed, would make (r_j/r_i)^p and (r_k/r_i)^p algebraic. The real numbers ln77, ln(r_j/r_i), ln(r_k/r_i) are Q-linearly independent by the multiplicative independence just proved. Since 1,p are Q-linearly independent, the classical [six exponentials theorem (Waldschmidt, Theorem 2.1)](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/DION2005proceedings.pdf) says that among the six exponentials of products of those two and three numbers at least one is transcendental. The products with 1 are positive rationals, and 77^p=11, so this contradicts algebraicity of both ratios. **At most two of the explicit infinite family C_i are algebraic.** In particular at least one of any three is transcendental. This does not identify the exceptional indices (if any). No general arithmetic conjecture is needed.

The six exponentials theorem is inherited; the family, its subrank/relational calculation and the deduction are our candidate contribution, not a claim of first priority absent full review. The ordinary graph implication is solely conditional on the proposed universality map.

## 4. Non-D-finite block counts and natural boundary (unconditional)

A simpler special case a=2,b=3,u=v=1 gives a_n=∑_j binom(n,j) min(2^j,3^{n−j}). Set p=ln3/ln6, q=1−p, A=2q/p>1, B=q/(3p)<1, C=exp(h(p)+p ln2). The inequalities follow from 2<3<4. Write θ={np}. Stirling's formula uniformly for j=floor(np)+l with fixed integer l gives, after division by C^n/√(2πnpq), a factor A^{l−θ} for l≤0 and B^{l−θ} for l≥1. Indeed expand the log binomial entropy to first order, using h'(p)=ln(q/p), and use the respective geometric factor on either side of the corner. For a uniform domination, adjacent ratios on the left satisfy a_{n,j-1}^{term}/a_{n,j}^{term}=j/[2(n-j+1)] ≤ρ<1 for all j≤floor(np) and large n. On the right the ratios are (n-j)/[3(j+1)]≤ρ'<1 for j≥ceil(np). The two central normalized terms stay bounded uniformly by Stirling. Dominated convergence (equivalently a finite window plus geometric tails) yields the uniform asymptotic

$$
a_n=\frac{C^n}{\sqrt{2\pi npq}}\big(G(\{np\})+o(1)\big),\qquad G(\theta)=\frac{A^{-\theta}}{1-A^{-1}}+\frac{B^{1-\theta}}{1-B}.
$$

The continuous periodic function G has nonzero Fourier coefficients for *all* integers l:

$$
\widehat G_l=\frac1{\ln A+2\pi i l}-\frac1{\ln B+2\pi i l}.
$$

This follows by integrating the two elementary exponentials, using the continuity at 0/1; A>1>B implies the two denominators cannot agree.

Let F(z)=∑_{n≥1} a_n z^n. Its radius is 1/C. Since p is irrational, the Cesàro mean of G({np})e^{-2πilnp} is \hat G_l (equidistribution of irrational rotation). Partial summation shows that for any bounded b_n of Cesàro mean μ,

$$
\sum_{n\ge1} b_n r^n n^{-1/2}=\mu\sqrt\pi(1-r)^{-1/2}+o((1-r)^{-1/2})
$$

as r↑1: the constant sequence gives the asymptotic by Riemann sums and the mean-zero sequence has partial sums o(n), so summation by parts against the positive decreasing weights bounds its contribution by an arbitrarily small multiple of the constant sequence's sum plus a fixed prefix. Applying this to the periodic factor, and noting the weighted o(1) error is of smaller order, yields

$$
F(r C^{-1}e^{-2\pi ilp})\sim\frac{\widehat G_l}{\sqrt{2pq}}\,(1-r)^{-1/2}.
$$

There are therefore singularities at a dense subset of the convergence circle. This circle is a **natural boundary**; in particular F is neither algebraic nor D-finite (a nonzero linear differential equation with polynomial coefficients would allow continuation away from finitely many singular points). Thus even exactly solvable finite-alphabet ternary capacities and ordinary tensor subrank sequences can exhibit arithmetic fluctuations and non-D-finite generating series. This does not conflict with the Round II polynomial-deficit conjecture: this example has a precise inverse-square-root deficit.

## 5. What survives recent breakthroughs, and the red team

**Conditional arithmetic refinement.** Under classical Schanuel the family C_i is algebraically independent. To see this for any finite subfamily, write x=ln7, y=ln11, z=x+y, s_i=ln r_i, and d_x=ln x, d_y=ln y, d_z=ln z. The tuple (x,y,s_i) is Q-linearly independent by the same largest-prime argument (with the separate primes 7,11), hence algebraically independent under Schanuel. Appending d_x,d_y,d_z preserves Q-linear independence: exponentiating any rational linear relation after clearing denominators would imply a multiplicative relation among the distinct polynomials x,y,x+y with an algebraic constant, which is impossible by algebraic independence and unique factorization unless all three powers vanish. Another application of Schanuel shows that the enlarged tuple B is algebraically independent, since its exponentials are algebraic or elements/rational functions of B.

Put t_i=y s_i/z and w=d_z−(x d_x+y d_y)/z+xy/z=ln C_0. The tuple B together with w,t_i is Q-linearly independent: multiply any linear relation by z. In the resulting polynomial the coefficients of y d_x and x d_x force the coefficients of d_x and w to vanish; the coefficients of x s_i and y s_i force those of s_i and t_i to vanish. All remaining terms are z times a linear relation in B, which is zero only trivially. Applying Schanuel to this enlarged tuple makes e^w and the e^{t_i} algebraically independent over the field generated by B, since w,t_i are rational functions of B and the other exponentials are algebraic over that field. Therefore C_i=(P_i−1)e^w e^{t_i} are algebraically independent: distinct monomials in the C_i expand to distinct monomials in e^w,e^{t_i}. The December [OpenAI Schanuel proof claim](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026) and [independent machine verification of the stated challenges](https://math.mit.edu/~drew/schanuel/index.html) make this a corollary path rather than an untouched century conjecture. Our transcendence existence theorem above is independent of that claim. Algebraic independence of the field of **ordinary graph** capacities remains a meaningful long-range research question: even the existence of one transcendental graph capacity was not verified in the focused literature search. The graph universality map, if it exists, would transfer the arithmetic complexity rather than rely on the solution of an unrelated transcendence conjecture.

**Failure of literal same-alphabet compilation.** Use a=7,b=11,u=v=1. At length one the edge alphabet consists of two stars; any two different edges from the same star share a projection and cannot form an independent pair, while each cross-star pair is admissible. The graph with those pair exclusions is K_7 disjoint union K_11, with capacity 2 (each strong-power mask is a clique, and there are 2^n masks). But the ternary count at length 2 is 1+2·7+1=16, yielding capacity ≥4. So simply reading off two-symbol constraints cannot produce the desired graph. Nontrivial encoding is necessary.

**Closest prior:** [Körner–Marton hypergraph capacity](https://ieeexplore.ieee.org/document/50381/), [Christandl–Fawzi–Ta–Zuiddam, geometric/tensor methods](https://arxiv.org/abs/2111.08262), [recent graph prefix/product laws](https://arxiv.org/abs/2612.24294), [2026 undecidable finite attainment with integer graph capacity supplied](https://hexagonmath.org/pdf/2612.07224v1). None of these statements by itself proves pairwise universality. The strong recent graph results concern finite prefix or attainment, not equality of hypergraph and graph capacities for arbitrary relations.

**First decisive milestone:** build an ordinary finite graph whose capacity is a positive integer power of one of the displayed transcendental family values, or show an obstruction to doing so that survives arbitrary finite graph gadgets. The proposed map is a major leap beyond the verified family and might be false. This is why it is an SSS-target research corridor screened only as speculative S* rather than an earned Millennium-scale conjecture.
