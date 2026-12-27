# Bounded-occurrence monotone 2-CNF has VNP-hard canonical normal forms

Round XXII independently screens the Boolean/IPS/VP–VNP corridor requested after the topological and spectral no-go results. The following exact reduction is a strong obstruction to a tempting complexity-preserving arithmetization principle. It does not solve VP versus VNP, Boolean P versus NP, IPS lower bounds or Quantum PCP.

## 1. Statement: easy Boolean circuits and easy un-reduced polynomials, hard canonical lifting

For a Boolean function f on N bits, let
\[
 \widetilde f(x)=\sum_{b\in\{0,1\}^N} f(b)
     \prod_{i:b_i=1}x_i\prod_{i:b_i=0}(1-x_i).
\]
This is its unique multilinear extension over any field (the evaluation functions at Boolean points form a basis, including in characteristic two). It is precisely the canonical normal form modulo the Boolean ideal (x_i²−x_i).

**Theorem.** There is a polynomial-time specified family of monotone width-two CNFs f_n, with an absolute bound on each variable occurrence, such that \(\widetilde f_n\) belongs to VNP and is VNP-hard in the circuit-size sense (polynomial-overhead transformation of a supplied arithmetic circuit) **over every field**. In fact f_n is a depth-two polynomial-size Boolean computation, and is represented modulo the Boolean ideal by a linear-size product of sparse quadratic factors. Thus even the canonical Boolean-ideal normal form of that restricted kind of small circuit need not be an easy arithmetic polynomial unless VP=VNP.

The reduction below uses only the classical Valiant completeness of the directed Hamiltonian-cycle polynomial over arbitrary fields (rather than the permanent, which equals the determinant in characteristic two). It is unconditional as a reduction; the superpolynomial consequence requires a VP≠VNP separation in the chosen field. Reports of a 2026 separation are not relied on or independently certified here.

## 2. Bounded-degree, weight-preserving independent-set encoding

Let n≥3. Use the Boolean input bits e_{ij}, i≠j, of the complete directed graph. The predicate recognizing whether precisely those edges constitute a single directed Hamiltonian cycle is deterministic polynomial time: verify each vertex has exactly one incoming and outgoing edge, then follow the successor pointer n steps and check one cycle containing all vertices. This can be unrolled into a polynomial-size Boolean circuit of fan-in at most two (e.g. compute all Boolean matrix reachability up to n steps); introduce copy gates to make fanout at most two. Convert each gate equation and the final acceptance requirement into Tseitin equivalence CNF of width ≤3, using only a constant number of clauses per gate and bounded occurrence of any variable. Each original accepting input has exactly one extension to the gate/copy variables. Clauses may be simplified to remove repeated literals/tautologies without changing solutions. No randomized complexity assumption is used.

Construct an ordinary graph G_n from the resulting formula:
- For each variable create a two-vertex clique of its truth choices.
- For each clause create a clique of its satisfying assignments to the variables in that clause (at most seven for a non-tautological clause with ≤3 distinct variables).
- Join a clause-assignment vertex to each incompatible variable-truth vertex.

All degrees are bounded by an absolute constant: within a variable gadget degree one, and at most seven per incident clause; within a clause clique degree ≤6 and at most three incompatible truth vertices. The size of G_n is polynomial in n. Set D equal to the number of variable and clause gadgets. Every independent set selects at most one vertex per gadget, so size ≤D. If size D, the variable choices define a truth assignment and the clause choices are uniquely forced, consistent and satisfying. Conversely each satisfying assignment gives a unique size-D independent set. Importantly there is no multiplicity from different clause witnesses or auxiliary gate assignments.

Let
\[
 I_G(y;t)=\sum_{I\ mathrm{independent}}t^{|I|}\prod_{v\in I} y_v .
\]
Assign y_v=x_{ij} when v is the truth-one choice of an original directed edge variable e_{ij}; all other y_v=1. Then under this weight projection,
\[
 [t^D]I_{G_n}=\mathrm{HC}_n(x),
\]
the directed Hamiltonian-cycle polynomial, with each monomial once. Thus the reduction works without cancellation or division even in characteristic two.

The Boolean predicate f_n(b) that b selects a vertex cover of G_n is the bounded-occurrence monotone 2-CNF ∧_{uv∈E}(b_u∨b_v); equivalently g_n(c)=f_n(1−c) checks whether selected vertices form an independent set. The sparse polynomial
\[
 P_{G_n}(x)=\prod_{uv\in E}(x_u+x_v-x_ux_v)
\]
has arithmetic circuit size O(|V|+|E|) and polynomial formal degree; its evaluations equal f_n on the Boolean cube over any field. Its unique Boolean-ideal normal form is \(\widetilde f_n\). The point is not a lower bound on P_{G_n} itself.

## 3. Odds transformation and division-free reduction

Let H(x)=\(\widetilde g_n(x)\). Direct substitution in the interpolating expression yields the exact identity
\[
 \boxed{\prod_{v\in V}(1+t y_v)\,
          H\!\left(\frac{t y_v}{1+t y_v}\right)=I_G(y;t).}
\]
Indeed every independent-set term acquires factors t y_v for selected vertices and 1 for unselected vertices after cancellation of the denominators. The expression is a polynomial identity; it may equally be interpreted as a formal series.

Given a circuit of size s for H, evaluate it over the truncated power-series ring modulo t^{D+1}. Each substituted coordinate is obtained by truncating the geometric inverse ∑_{j=0}^D(−t y_v)^j and multiplying by t y_v; multiplication of truncated-series vectors uses O(D²) arithmetic operations, addition O(D). The scalar field can be arbitrary, no division or choice of interpolation points is necessary. Multiply the outside factors and extract the D-th coefficient, with polynomial overhead in n,s. Apply the weight projection of §2. Thus small arithmetic circuits for H would give small circuits for HC_n. The normal forms of f and g differ only by the linear-size substitution x↦1−x. Finally H∈VNP: summing over Boolean c, multiply the independent-set clause indicators ∏_{uv}(1−c_uc_v) of polynomial degree and the interpolation factors ∏_v(c_v x_v+(1−c_v)(1−x_v)). This is a VNP witness with polynomially many variables, polynomial degree and polynomial-size VP circuit. The same applies to the monotone vertex-cover lift. QED.

The reduction proves VNP-hardness under a polynomial-overhead transformation **given the circuit description**, in Hrubeš’s circuit-size sense. This is not the stronger claim of p-projection, nor standard black-box oracle c-reduction over finite fields (an oracle on F-points need not supply truncated-ring evaluation). All field issues for the circuit-description transformation are handled by the formal series method. In characteristic ≠2 a simpler calibration is the multilinear extension of the permutation-matrix predicate: its degree-n homogeneous component is permanent, even though permutation checking is AC⁰. The Hamiltonian-cycle encoding is the all-fields and bounded-occurrence refinement.

## 4. Proof-complexity significance and limitations

The Boolean ideal has a canonical, unique square-free normal form. It is natural to seek a proof complexity obstruction in this quotient. The theorem shows why the cost of materializing this unique representative cannot be assumed comparable to the cost of an ordinary sparse algebraic circuit or a Boolean computation: even small products of bounded-occurrence degree-two clauses become VNP-complete under that operation. Consequently a putative universal polynomial-cost compiler from ordinary Boolean algebra/IPS-style representations to multilinear normal form would imply VP=VNP. In particular a high complexity of the canonical extension of a Boolean predicate cannot by itself establish a Boolean circuit lower bound: the predicate in our construction is already explicit AC⁰.

This does not establish a lower bound on IPS certificates or Frege proofs, and does not link all VNP-complete lifts to hard decision tasks. It rejects an attractive but invalid bridge independently of the old topological Betti, universal fan-host, proof nerve and single-copy quantum witness shortcuts. A positive flagship would require a complexity monotone that survives Boolean-ideal semantic equivalence with controlled cost, without simply defining VP/VNP or P/NP in new language. No such candidate meeting the user's strict conditions was established in this round.

## 5. Literature firewall

The classical Hamiltonian polynomial VNP-completeness is the sole complexity-theoretic black box for hardness (see also the [MFCS 2026 account](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.90)). Most importantly, [Pavel Hrubeš, On hardness of multilinearization, and VNP-completeness in characteristics two (2015), Theorem 1 and §3.1](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf) already proves monotone 2-CNF multilinearization is VNP-hard over arbitrary fields and explicitly distinguishes circuit-size hardness from standard c-reductions in finite fields. We credit this general barrier; the narrower contribution here is an explicit, bounded-occurrence, parsimonious Hamiltonian verifier gadget and division-free formal-series reduction in every characteristic. We do not assert a first proof of monotone 2-CNF hard multilinearization, or that the bounded-occurrence refinement is previously unknown. Other nearby primary sources include [Orzel–Srinivasan–Tavenas–Yehudayoff, The Algebraic Cost of a Boolean Sum (FSTTCS 2025)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2025.47), [Lower Bounds in Algebraic Complexity via Symmetry and Homomorphism Polynomials, January 2026](https://arxiv.org/abs/2601.09343), and [Programmable Polynomial Graphs, December 2026 v2](https://arxiv.org/abs/2612.29353v2), the latter also using deterministic Hamiltonian verifiers in an unrelated polynomial-family encoding. This audit neither claims priority for all Boolean-sum hardness nor relies on the correctness of any recent hierarchy-separation report (for example [OpenAI November 2026](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/README.md), whose exact theorem is reported with a formal proof but is not independently audited in this round). Its precise restricted canonical-normal-form reduction and weight-preserving gadget are given here in full; external priority review remains necessary. No seventh flagship nomination.
