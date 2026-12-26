# Original — Online Compactness and Revision Dichotomy (OCRD)

**26 December 2026 UTC. Origin: Original proposed structural classification. Screening: S*, SSS-track.** Static CSP theory supplies both the algebraic language and the known dichotomy; the proposed increment is an intrinsic online minimax law independent of any bound on computation. A general upper bound is unproved; priority is provisional.

## 1. Question and exact mathematical model

Even with arbitrarily powerful computation, a solver cannot predict constraints not yet revealed. Can mathematical structures be classified according to the number of times a correct, currently feasible choice must be revised?

Let Γ be a finite relational template on a nonempty finite set A, expanded by every singleton unary relation (constants). Let P_n be the family of all nonempty primitive-positive (pp) definable subsets of A^n, allowing equality, existential auxiliary variables and conjunctions. Consider the following perfect-information game:
- Initially R_0=A^n.
- Given R_t, the solver selects x_t∈R_t.
- The adversary may reveal any nonempty proper pp relation R_{t+1}⊊R_t. The solver must select an element of the smaller feasible relation.
- One unit of cost is charged whenever the selection changes. The initial choice is free. The adversary can stop at any stage.

Let v_Γ(n) be the deterministic minimax revision cost. Players have unrestricted computational power and complete knowledge of Γ, but the solver is causal, not clairvoyant. The strategy may depend on n.

A Taylor polymorphism is an idempotent term operation preserving Γ, of some finite arity k≥2, satisfying for each input position i a term identity t(u_1,…,u_k)=t(v_1,…,v_k) where u_j,v_j∈{x,y} and u_i≠v_i.

**Conjecture (primary finite-prefix dichotomy).**

$$
\boxed{\Gamma\text{ has a Taylor polymorphism}\quad\Longleftrightarrow\quad
v_\Gamma(n)\le C_\Gamma(n+1)^{c_\Gamma}\ \text{ for all }n .}
$$

The non-Taylor implication is proved below. The question is whether every Taylor template has polynomial revision rank or whether algebraically tractable languages admit intrinsically exponential causal correction dynamics. This is not the CSP P/NP dichotomy about solving a fully specified static instance.

A stronger separate research question asks for **one** online strategy (not one strategy for each n) which, on countably many variables and any increasing stream of finite satisfiable constraints, has polynomially many revisions on every first-n prefix simultaneously and runs in polynomial time per finite stage. We do not conflate this with the main minimax assertion or assert that the primary conjecture implies the stronger one.

## 2. Exact recursion and equivalence to stream semantics (unconditional)

Let v(R) be the minimax remaining cost when the current relation is R, including the free choice in R. Then

$$
v(R)=\min_{x\in R}\max\Big(\{0\}\cup
\{1+v(T):T\in\mathcal P_n,\ T\subsetneq R,\ x\notin T\}\Big).
$$

A lazy strategy never changes its selected point while that point remains feasible. It suffices to consider lazy strategies: simulate any strategy virtually, keep the actual old choice while feasible, and when eliminated synchronize with the virtual choice. Each actual revision charges at least one virtual revision since the most recent synchronization; these intervals do not overlap. Under lazy play with x fixed, intermediate restrictions that retain x have no cost and cannot give the adversary anything unavailable by revealing the first restriction that excludes x directly from R. Induction on |R| proves the recurrence.

The finite prefix game is equivalent to an adversarial stream of finite Γ-constraints, all finite prefixes satisfiable. Their projected feasible assignments on the first n variables form a descending chain of pp relations. Conversely any shrink to T⊊R in the game can be implemented by appending a pp formula defining T with fresh auxiliary variables sharing only those n principal variables. The resulting projection is R∩T=T because the fresh auxiliary witnesses are independent of prior ones. If the constraints of this formula are revealed one at a time, each intermediate stage is satisfiable (the completed stage is). A forced change between the old and final choices still entails at least one revision. This proves the precise adversarial interpretation, not just an analogy.

For finite Γ and n the invariant is computable even without efficient resources: by the finite Pol–Inv theorem pp-definability has the invariant-relation criterion. For a putative R a violating polymorphism needs at most |R| inputs, since duplicate inputs can be identified. Exhausting all such finite operations and then all relations and applying the recurrence terminates. This makes the open problem a structural growth rate, not undecidability of the finite instances.

## 3. Non-Taylor exponential lower bound (unconditional, using the classical algebraic theorem)

For a finite pinned template without a Taylor polymorphism, the standard finite algebraic alternative gives a pp interpretation of Boolean satisfiability with some fixed dimension d (see [Barto–Pinsker](https://arxiv.org/abs/1602.04353) and [Barto–Kozik](https://lmcs.episciences.org/673/pdf) for the finite algebraic framework). The interpretation uses a pp domain of d-tuples and a pp-definable equivalence relation to encode Boolean values. On dn principal coordinates encode n Boolean variables, imposing the domain conditions first. Every Boolean string has an encoding.

Whenever the solver chooses an encoding of a Boolean string b, append a pp gadget that forbids exactly b at the quotient level. The Boolean relation is the length-n clause OR_i(x_i≠b_i); it is expressible by a conjunction of bounded clause relations with fresh existential Boolean variables, followed by their pp translations in Γ. All remaining Boolean strings still have compatible encodings and independent fresh witnesses. Repeat until only one remains. Each round eliminates the current chosen principal tuple and forces a revision. Thus

$$
\boxed{v_\Gamma(dn)\ge2^n-1.}
$$

This is an unconditional deduction using the cited established finite pp-interpretability alternative, not a computational hardness assumption. It applies also to adaptive randomized solvers if the adversary sees the realized choice. Computational speed cannot remove the revisions because each prior answer is made mathematically infeasible. Padding coordinates provides a corresponding exponential rate up to constant rescaling of n.

## 4. Proven positive classes

### 4.1 Semilattice polymorphisms

Take the order a≤b iff a∧b=a for the binary meet polymorphism. Every nonempty pp relation is closed under coordinatewise meet. The meet of all feasible assignments is itself feasible. When the relation shrinks this meet increases coordinatewise. A coordinate can increase strictly at most |A|−1 times. Thus v_Γ(n)≤n(|A|−1).

This also works in the full stream model simultaneously for all prefixes: take the coordinatewise meet of the nonempty finite solution relation on all currently constrained variables, and the meet of the whole domain at unmentioned variables. Old projected solution sets only shrink. The meet can be computed by checking possible coordinate values using the pinned CSP solver. Under the standard static tractability theorem for Taylor templates these checks are polynomial-time in the finite instance.

### 4.2 Near-unanimity polymorphisms

Suppose Γ has a k-ary near-unanimity polymorphism (k≥3): t(b,a,…,a)=…=t(a,…,a,b)=a. The classical Baker–Pixley projection theorem states that a relation invariant under such an operation is determined by its projections onto at most k−1 coordinates. If a feasible pp relation strictly shrinks, at least one of these projections strictly shrinks. The total number of possible strict losses of projected tuples on n coordinates is bounded by

$$
\sum_{j=0}^{k-1}\binom nj |A|^j .
$$

A fixed global lexicographic feasible choice changes its first n coordinates only if their projected feasible relation shrinks. Consequently the revision cost is O_Γ(n^{k−1}); the same solution applies to all prefixes simultaneously and lexicographic satisfaction is implemented by pinning and polynomial-time feasibility tests.

### 4.3 Affine polymorphisms

When Γ admits the ternary operation x−y+z of a finite abelian group structure on A, every nonempty pp relation is a coset of a subgroup of A^n. A strict containment reduces cardinality by a factor at least 2. Therefore at most n log₂|A| strict shrinks occur and lexicographic selection suffices. For vector spaces over a fixed prime field one can use the corresponding linear dimension bound. As before, this is simultaneous across prefixes and per-stage polynomial time for the tractable affine language.

These three results do not infer the general Taylor case from the known static algorithm.

## 5. A new general Taylor obstruction to singleton deletion adversaries

A stronger adversarial property than a long chain is the ability to delete **any** current point without disturbing closure under t. The following elementary but structural obstruction holds.

**Proposition.** Suppose t is a k-ary Taylor operation on a q-element finite domain, S⊆A^n is closed under t, and S\{x} is closed under t for every x∈S (empty sets vacuously closed). Then

$$
|S|\le\sum_{j=0}^{k\binom q2-1}\binom nj\left(\binom q2\right)^j,
$$

for q≥2, with the trivial singleton-domain case immediate. Thus |S| is polynomial in n for fixed t,A.

**Proof.** First t acts conservatively on S as a relation of tuples. If t on k input tuples produces an output z not equal to any of them, closure gives z∈S, and all input tuples lie in S\{z} while the output does not. Contradiction.

Say S Natarajan-shatters d coordinates if on each such coordinate a pair of distinct allowed values can be specified and every choice of those pairs is realized in the projection of S. If d≥k binom(q,2), at least k of the shattered coordinates have the same unordered value pair B={a,b}. For each i∈[k] there is a vector w^(i)∈B^k for which t(w^(i))≠w_i^(i); otherwise t on B would behave as the i-th projection, violating the Taylor identity at position i evaluated at a,b. Using shattering, select k tuples from S so that the columns at the designated k coordinates are precisely the vectors w^(i). The coordinatewise output differs from the i-th tuple at its designated coordinate, for every i. This contradicts conservativity. Hence the shattering dimension is <k binom(q,2).

For completeness, the generalized Sauer–Shelah count for Natarajan dimension ≤d is |S|≤Σ_{j≤d} binom(n,j)binom(q,2)^j. Induct on n by projecting off the last coordinate. For each unordered pair B, the strings whose fibre contains both labels of B have shattering dimension ≤d−1, since shattering there plus the final coordinate would shatter d+1. The excess over the projection size is bounded by the sum of these pair-fibre sizes (r−1≤binom(r,2) for every fibre of size r). Pascal's recurrence proves the count. QED.

This blocks the direct strategy used on non-Taylor templates (individually delete each selected point from an exponentially large set) when every such singleton deletion must itself be invariant. It does not exclude exponentially many adaptive batch deletions, which is exactly the unresolved positive direction.

## 6. Red team: even Taylor does not make lexicographic minimization safe

On A={0,1,2}, let t be a commutative idempotent conservative binary tournament operation, with cycle 0 beats 1, 1 beats 2, 2 beats 0 (t selects the winner, t(a,a)=a). Include all singleton pins, each unary two-element subset B, and the ternary graph G_B={(x,y,t(x,y)):x,y∈B} of the restricted operation. The global t preserves these relations: each pair is closed, and t on each pair is a commutative associative semilattice, so preserves its graph. Since t is commutative and idempotent it is Taylor. 

For every fixed total order on A, some pair B has its higher-ordered value winning in the cycle; call the lower value 0 and higher 1 within that pair. On B, t is Boolean OR. Restrict all n principal variables to B. Every lexicographic suffix of B^n is upward closed coordinatewise and admits a monotone CNF representation (one clause for each maximal excluded assignment, which forbids its downward closure). Each monotone OR clause is pp-definable by the binary OR operation graphs G_B and a pin of its output to 1. Thus the adversary can successively append fresh gadgets whose projected feasible relations are the lexicographic suffixes deleting the current lex-minimum one by one. Every stage remains satisfiable and the lex-minimum strategy changes exactly 2^n−1 times.

This is a counterexample to every fixed-domain-order lexicographic solver on this Taylor template, not a refutation of OCRD: an algebra-aware strategy may choose another point and remain stable in these particular suffixes. Generic lex minimization plus the static Taylor CSP algorithm cannot be a proof of the new conjecture.

## 7. Literature and century-scale program

The algebraic CSP dichotomy is established; [Barto–Kozik on absorption and Pol–Inv](https://lmcs.episciences.org/673/pdf), [Barto–Pinsker on pp-interpretability](https://arxiv.org/abs/1602.04353), the [2026 categorical framework](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.54/LIPIcs.LICS.2026.54.html), and [2026 compactness and choice work](https://lmcs.episciences.org/18764) give the neighboring setting. Few-subpowers, bounded-width and online learning results have related algebraic or sequential content; no exact nested-pp minimax revision classification was located in our focused search. The ingredients from existing universal algebra are credited.

The conjecture survives exponential AI growth in the sense that its minimax cost is defined with **unlimited** per-round computation. The established exponential lower bound is caused by new information, not computational slowness. If the conjecture is true, a new program opens: determine the sharp polynomial degree per clone; characterize the stronger simultaneous-prefix strategy and its time cost; study randomized or stochastic revelation; extend to infinite-domain tame templates. If false, the counterexample identifies an algebraically efficient language in which causal correction itself has exponential complexity. The lifetime of these questions does not depend on a single machine's runtime.

**First target:** the general Taylor upper bound or a tractable counterexample, starting with conservative cyclic tournament templates and adaptive batch deletion. Current screening S*, not a certified SSS problem.
