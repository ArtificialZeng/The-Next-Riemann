# Joint proof-row information: exact linear-dual calibration and sharp semantic obstruction

## 1. Row-verifier model and the interpolation obstruction

A table f:{0,1}^n→{0,1} is presented by query access to its N=2^n rows. Consider ordinary fan-in-two Boolean circuits with AND/OR, constants and free literal negations (if negations are charged, use the indicated larger budget). For a fixed size s define the YES class of tables computed by circuits of size ≤s. A deterministic proof verifier has an unrestricted proof string and adaptive row queries, and is sound if it never accepts any proof of membership in the *complement* on any YES table. Completeness is required only for NO tables of interest. A semantic row certificate is a set S of rows on which the restrictions cannot agree with any YES table. This is not an unrestricted bit-size proof measure: the formulas or circuit descriptions may themselves give other access to the values.

Any k≥1 labeled distinct inputs extend to a circuit of size at most 3(k−1) binary gates. Construct a coordinate decision tree by recursively selecting a coordinate splitting the current set of ≥2 distinct samples. Leaves are labeled constants. The full binary tree has exactly k leaves and k−1 internal nodes; each mux x?u:v uses (x∧u)∨(¬x∧v), three binary gates. If NOTs charged, add at most k−1. If an accepting transcript reads k rows with 3(k−1)≤s, interpolate those rows with such a YES circuit. The same proof and deterministic transcript is accepted on that table, contradicting soundness. Hence every accepting transcript on every NO table reads at least floor(s/3)+2 distinct rows, provided such a NO table exists (then the bound cannot exceed N). Equivalently any unsatisfiable subset of the circuit-witness evaluation-row blocks requires that many blocks. With NOTs charged replace 3 by 4. This is an unconditional support lower bound, not an EF or IPS size lower bound; the proof system is unrestricted only in certificate content, with a restricted access interface.

Linear order is necessary in this universal interpolation statement. For k≤n, take the k unit inputs e_i, labeling floor(k/2) positive and ceil(k/2) negative. A circuit that ignores at least one coordinate from each label class cannot distinguish those inputs (all its used coordinates are zero). Thus it depends on ≥floor(k/2) distinct variables. A fan-in-two connected output cone with s binary gates and unary negations depends on at most s+1 distinct input variables, from counting incoming edges on the cone. This gives a lower bound floor(k/2)−1. Read-row and gate bounds cannot be confused with complexity in N (the full table length): the lower bound is at most linear in N. The proof is valid without any cryptographic assumption.

## 2. Exact dual formulation for many marked requests

Take a binary linear code C≤F₂^N representing a hypothesis class. Choose k tables f₁,…,f_k such that their images in F₂^N/C are independent. We want one shared row set S certifying **every** nonzero linear combination of these marked tables to be outside C. Define
$$
D_C(f_1,\ldots,f_k)=\min\{|S|: (a_i)\ne0\implies (\sum a_i f_i)|_S\notin C|_S\}.
$$
This is an exact coupled rank/information cost, with infinity if the global cosets are dependent. For subspace W≤C^⊥ define its syndrome map
$L_f(h)=(\langle h,f_1\rangle,\ldots,\langle h,f_k\rangle)$.
Then
$$
D_C(f)=\min\{|\operatorname{supp}W|: W\le C^\perp,\ \dim W=k,\ L_f|_W\text{ an isomorphism}\}.
\tag{2}
$$
Here supp W is the union of supports. Proof: the annihilator of C|_S is exactly the set of restrictions of dual words h∈C^⊥ supported on S, by extending by zero. All k marked cosets are independent on S iff this annihilator's pairing with the span of the marks has rank k. Select k dual words spanning all k syndromes; their span W has dimension k and projects isomorphically. Conversely such W ensures independence by linear algebra. ∎

This is a relative generalized Hamming-weight viewpoint (generalized Hamming weights are classical, Wei 1991). The marks constrain which k-dimensional dual subspace is allowed; unmarked minimum distance alone does not determine (2). For any code whose dual minimum nonzero weight is w, every nonzero h∈W has weight ≥w. Every active coordinate has exactly 2^{k-1} codewords of W equal to one there (nonzero linear functional on W), hence
$$
2^{k-1}|\operatorname{supp}W|=\sum_{h\in W\setminus0}\operatorname{wt}h\ge(2^k-1)w.
$$
Consequently
$$
D_C(f)\ge\left\lceil(2-2^{1-k})w\right\rceil.
\tag{3}
$$
The proof uses the entire k-dimensional family, not just k individual certificate sizes. For example an unmarked multiset of identical marginals cannot distinguish independent from dependent marks. More importantly this lower bound is exactly attainable for a nontrivial whole family below.

## 3. Exact all-mark Reed–Muller calibration

Let C=RM(r,n), functions on F₂^n representable by multilinear polynomials of degree ≤r, 0≤r<n. Multilinear monomials give a basis of all functions (inclusion-exclusion on the cube), so dimension C=Σ_{j=0}^r binom(n,j). Two monomial evaluations pair to zero unless their union uses all n variables. Hence RM(n−r−1,n)⊆C^⊥, and binomial dimension symmetry gives equality. The minimum nonzero weight of degree≤d functions is 2^{n-d}: write f(x',x_n)=g(x')+x_n h(x') with deg h≤d−1. If h≠0 each coordinate with h=1 contributes one to wt(g)+wt(g+h), and induction on n gives wt≥wt(h)≥2^{n-d}. If h=0, induction on g gives same after doubling (or the constant case d=n). Indicators of codimension-d coordinate subcubes attain it. Thus the dual minimum w=2^{r+1}.

For **every** f∉RM(r,n), the minimum rows certifying that fact is exactly 2^{r+1}. Lower bound (3) with k=1. For upper bound, some (r+1)-fold coordinate difference of f is nonzero: in its multilinear expansion choose an (r+1)-subset of a nonzero larger-degree monomial; taking those differences leaves a nonzero polynomial (distinct surviving monomials remain distinct), and evaluate at an assignment where it equals one. Its 2^{r+1} rows have odd XOR whereas every degree≤r polynomial has zero XOR. This is exact deterministic access support for any nonmember.

Now suppose n≥r+2, 1≤k≤r+2. In a specific family take q=r+2 and the coordinate q-cube with other variables zero. Let
$$
f_i(x)=\prod_{1\le j\le q,\ j\ne i}x_j,\quad
h_j(x)=x_j\prod_{l=q+1}^n(1+x_l),\qquad i,j≤k.
$$
Each f_i has degree r+1. The h_j have degree n−r−1 and are dual words. Summing over the cube gives \$\langle f_i,h_j\rangle=1$ iff i=j: otherwise the factor x_j already occurs and the remaining product misses x_i, giving even sum. Hence each mark is independent modulo C and the k-dimensional space W=span(h_j) pairs isomorphically. Every nonzero h∈W is the indicator of a hyperplane-complement of half the q-cube; wt h=2^{r+1}. The union support is precisely the cube points with at least one of the first k coordinates nonzero, of size 2^{r+2}−2^{r+2-k}. By (3) this is optimal:
$$
\boxed{D_{RM(r,n)}(f_1,\ldots,f_k)=2^{r+2}-2^{r+2-k}}.
\tag{4}
$$
This exact multivariate shared-access minimum is subadditive relative to certifying k marks independently, which would cost k·2^{r+1}; the ratio tends to zero as k and r grow together. For k=2 it is 3·2^r rather than 4·2^r. At k=q the shared support is the full q-cube minus its origin. In contrast for disjoint block codes, shared support can be additive: take C^⊥ generated by k disjoint indicators of weight w, with marks picking one coordinate in each block. The unique k-dimensional syndrome-isomorphic subspace is the entire dual and its support kw. Identical individual minimum support w therefore cannot predict the mixed cost; the overlap geometry enters (2). These are model-level exact code/certificate theorems, not general unrestricted proof-size results.

## 4. Relation to formal proof complexity

A reflection tautology that stores the full truth table as a formula, or a circuit describing it succinctly, is not subject to this same oracle restriction. An EF or general IPS proof may use identities and extensions across all rows without any literal row-query transcript. Even if a refutation mentions a small set of clauses, substitutions and implicit proof systems must be analyzed separately. Thus (2) is a precise support invariant and a nontrivial positive two-object calibration, not a derivation of either P≠NP or NP≠coNP. The firewall discusses actual meta-complexity/EF couplings and why no full-fledged axiom has cleared Gates 4–5.

## 5. Exact quantum access calibration and genuine unbounded classical/quantum separation

In the oracle model the verifier may use any fixed classical or quantum witness, and arbitrary prior computation independent of the hidden table except through queries. **Perfect soundness** means acceptance probability zero for every YES table and every witness. Any NO table of interest must admit positive acceptance probability. This is stronger than bounded-error soundness. Gate/witness-size and time budgets are not included in these query minima.

For RM(r,n) let M=2^{r+1}. Uniform codewords are exactly (M−1)-wise independent in the row bits: every set of ≤M−1 coordinate functionals on the code is linearly independent, since a dependence would be a nonzero dual word of weight <M. Thus the joint restriction on such a set is uniform.

**The exact quantum query threshold is M/2** (classical threshold is M by §3). Fix a witness that would be accepted with positive probability on a nonmember f. It can be fixed as a pure state, by convexity/purification, and independent of the input for this argument. Defer intermediate measurements. In the standard bit-query oracle, any matrix entry is affine in a single table bit (or ±1 in the phase oracle). After q queries, every amplitude is a multilinear polynomial of degree ≤q, reducing squares of bits to bits. The acceptance probability is a real multilinear polynomial of degree ≤2q. If 2q<M, its expectation over uniform low-degree tables equals its expectation over the full uniform Boolean cube, by independence. Perfect soundness makes the first expectation zero. All acceptance probabilities are nonnegative, so the second expectation zero forces zero at every table, contradicting the chosen witness. For attainability, the witness specifies the (r+1)-cube with odd parity from §3. Pair its M vertices; a single query on an equal superposition of the two row labels followed by a two-dimensional Hadamard transform recovers the XOR of each pair exactly (Deutsch's procedure). Sum those values to check the odd parity with M/2 queries. No quantum witness is needed. Thus even allowing arbitrary quantum proofs the threshold is exact.

**A native MCSP promise-sector gap with one query.** A fan-in-two circuit with s binary gates depends on at most s+1 coordinates. With s=n−2, every YES table misses a variable. Its full parity Fourier coefficient
$$
2^{-n}\sum_{x\in F_2^n}(-1)^{f(x)+x_1+\cdots+x_n}
$$
is therefore zero by cancellation in that variable. A verifier starts a uniform superposition of input labels, makes one phase query, then applies H^{⊗n} and accepts the outcome (1,…,1). Its acceptance probability is exactly the square of this coefficient. For the actual n-variable parity table this probability is one, and for all YES circuits zero. No zero-query verifier can accept with perfect soundness since its output distribution would depend only on the fixed witness. In contrast every classical sound accepting transcript on precisely the same parity table needs floor((n−2)/3)+2 distinct rows by §1. This is a growing separation between access models in the *same size-bounded circuit class*, not a claimed all-NO quantum recognition algorithm.

**Universal quantum floor (all-NO interface).** Every truth table of Hamming weight ≤q has a DNF of at most q minterms and at most qn binary gates with free literal negations. If qn≤s, perfect soundness forces the accepting projection of the q-query state to vanish on every table of weight at most q, for each fixed witness. Its vector-valued amplitudes are multilinear polynomials of degree ≤q. The coefficient of a monomial S (|S|≤q) is the alternating finite difference over the points 1_T, T⊆S; each of those is a YES table, so every coefficient vanishes. Therefore no NO table can be accepted with qn≤s. This general bound is weaker than the classical linear-in-s floor, and not asserted optimal.

These statements use the classical polynomial method as an explicit elementary proof, not an unverified quantum lower-bound preprint. They do not show quantum advantage for native Extended Frege or IPS proof size. Bounded-error verifiers would require a separate quantitative approximation theory.

## 6. Finite-class positive upper certificate and exact perfect-soundness randomized boundary

For a finite hypothesis class of cardinality A, if f is at normalized Hamming distance at least δ>0 from it, independently sampling m rows leaves at most A(1−δ)^m expected surviving hypotheses. Choosing m so this is <1 gives a deterministic row set of size at most m with no survivors. Repeated rows may be discarded. For the size-s circuit class, explicit gate lists give log A=O(s log(n+s)+log n), yielding a general O((s log(n+s)+log n)/δ) support bound, subject also to N. For uniformly random tables on any fixed m distinct rows, probability of agreeing with some YES hypothesis is ≤A·2^{-m}. This is only a finite counting calibration, not derandomization.

For randomized classical certificates of perfect soundness each accepting random path must still use at least M rows in the RM example. More quantitatively, if a fixed proof and q<M adaptive queries accept a specified nonmember with probability c, a uniformly random low-degree table matches each of its accepting row transcripts with probability at least 2^{-q}, because projections onto the distinct queried rows are uniform. Hence the average YES acceptance is at least c2^{-q}; soundness zero is impossible. This quantitative weak bound alone does not exclude constant-error soundness.

## 7. Exact tensor direct-sum of perfect-soundness quantum proof queries

Here the oracle has k separately queryable truth tables; one query to a superposition of table indices and row indices also counts as one query. The promise to certify is that every table separately lies outside a binary linear code C. Soundness is perfect whenever **at least one** table is in C, even with arbitrary entangled witnesses. This is distinct from counting a shared row set in §2, and distinct from requiring the k cosets to be linearly independent.

Let w be the nonzero dual minimum weight and δ=ceil(w/2). Every positive-acceptance quantum verifier needs at least kδ queries. This is a direct-sum lower bound in total queries, including coherent queries across tables, not just a sum of separate classical proofs.

**Proof.** Fix a witness which is accepted with positive probability at one all-NO tuple. An accepting scalar amplitude of the verifier is nonzero there. Expand this amplitude as a Fourier polynomial on the k table blocks, using Walsh characters indexed by row subsets S_i⊆[N]. Every term has total weight Σ_i|S_i|≤q if the verifier makes q queries: a query matrix has entries affine in a single bit, and changing from bits to Walsh characters preserves degree. Perfect soundness says this amplitude vanishes on every tuple with any block in C.

Two Walsh characters restrict equally to C iff their index subsets differ by a word of C^⊥; the distinct restrictions are linearly independent characters of C. Therefore for each i, any fixed indices of all other blocks, and every coset of C^⊥ in the i-th index, the sum of the coefficients along that coset is zero (restrict the amplitude to C in block i, Fourier-expand the unrestricted blocks). Each coset has at most one index of weight <δ: otherwise the difference is a nonzero dual word of weight at most 2(δ−1)<w.

Choose a nonzero coefficient. If its block-i index has weight <δ, the zero-sum identity in its coset forces a different nonzero coefficient in that same coset with all other block indices unchanged; the new block-i weight is at least δ. Process i=1,…,k. Already processed indices are never changed. A resulting nonzero coefficient has total weight ≥kδ. Thus q≥kδ. This proof also handles arbitrary fixed entangled witness amplitudes and all coherent oracle access within the stated model. ∎

For Reed–Muller all nonmembers have a parity witness of size M=2^{r+1}; the verifier can accept a tuple by checking k witness cubes using M/2 queries each. Therefore the exact total-query minimum for the all-nonmember assertion is **k·2^r**, even allowing arbitrary entangled proofs and superpositions across table indices. Classically any accepting transcript needs k·2^{r+1} bit queries: if fewer than M were read in some block, replace that block by a matching codeword, contradicting soundness. Separate parity witnesses attain this lower bound. These exact additive bit-query costs coexist with the highly subadditive *row-set* cost (4) and logarithmic amortized program-work cost (1) in the separate verified-work manuscript. The three measures cannot be treated as one universal conservation law. For the stronger all-independent assertion the same lower bound applies (a single codeword destroys independence), but no matching general quantum upper bound is claimed.
