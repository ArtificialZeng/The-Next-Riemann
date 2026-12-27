# Post-quantum consequences, genuine limits, and the geometric configuration game

**All hardness and pseudorandomness conclusions are conditional on Round XXIX CFDA, unchanged.** This is not a cryptographic security certification. The finite-field source has public parameters; its conjectured security is against circuit distinguishers of *classical* strings, including quantum circuits given the bits in basis registers. We distinguish that model from unrestricted black-box coherent access to the inverse function on the full field.

Write
$$
q=2^d,\quad B_d=\lfloor2^{\sqrt d}\rfloor,\quad S_d=\lfloor2^{d^{2/3}}\rfloor,\quad
\epsilon_d=2^{-d^{1/4}}.
$$
For each marked configuration $A$ of $N\le B_d$ distinct simple poles, CFDA bounds the advantage of every size-$S_d$ Clifford+T experiment on $\mu_A$ versus $U_N$ by $\epsilon_d$. The following bounds leave explicit slack for circuit compilation; in particular they do not promise a reduction that uses all $S_d$ gates and then evaluates a verifier for free.

## 1. Uniform efficient field representation and an ordinary post-quantum OWF

The full long output has length $2^{\sqrt d}$, superpolynomial in the seed length $d$. It is **not** by itself a standard polynomial-time one-way function (OWF) at security parameter $d$. CFDA instead permits polynomial-length projections. A single bit of an inverse-trace source can be evaluated efficiently; we give a uniform representation with no nonuniform irreducible-polynomial advice.

For $d=2^j$ use a quadratic tower. Start with $K_1=\mathbb F_2$ and $t_1=1$ of absolute trace one. Having constructed $K_r$ and $t_r$ of absolute trace one, take
$$
K_{2r}=K_r[\theta]/(\theta^2+\theta+t_r),\qquad t_{2r}=t_r\theta.
$$
The polynomial is irreducible: the trace of $z^2+z$ is zero, and this map on $K_r$ has kernel exactly $\{0,1\}$, so its image is the entire trace-zero hyperplane. The nontrivial automorphism sends $\theta$ to $\theta+1$ and relative trace $\theta$ is one. Hence the absolute trace of $t_r\theta$ in the quadratic extension is one. This builds the fields recursively. Use the ordered basis induced by the tower. Recursively multiplying two elements in a quadratic extension takes a fixed number of multiplications and additions in the preceding field, hence a polynomial in $d$ Boolean operations. Inverse of a nonzero element can be computed by exponentiating to $2^d-2$ with $O(d)$ multiplications; define inverse of zero to be zero. Absolute trace is the sum of $d$ conjugates by squaring. All algorithms are uniform polynomial time in $d$.

For arbitrary security parameter $n$, put $d=2^{\lfloor\log_2 n\rfloor}$ and use the first $d$ input bits as a point $x\in K_d$ (ignore the remaining bits). Set $N=4d$ and for sufficiently large $d$ use the first $N$ distinct binary-indexed field elements $a_i$, $f_i(x)=1/(x-a_i)$. Define the total function $F_n$ by evaluating the $N$ trace bits, with inverse-zero convention. For finitely many small $n$ use an arbitrary total function of length $4d$. For large $d$, $N\le B_d$ and $N\ge2n$. $F_n$ is uniform polynomial-time by the tower construction. Its uniform-input law differs from the projective good-domain law by at most
$$
\delta_d=\frac{N}{q}+\frac{1}{q+1-N}.
$$
Indeed, condition the uniform affine seed on avoiding all $N$ poles; only the excluded mass $N/q$ changes the output law. Adding the single point at infinity to the remaining uniform set changes it by at most $1/(q+1-N)$. Thus for every permitted circuit the advantage on $F_n(U_n)$ versus $U_N$ is at most $\epsilon_d+\delta_d$. The range has at most $q$ outputs.

**Theorem 1 (quantitative PQ-OWF).** For all large $n$, every nonuniform classical or quantum inverter of gate size $\le S_d/2$ that outputs a candidate $n$-bit preimage has inversion success (any preimage counts) at most
$$
\Pr_{x\sim U_n}[F_n(\mathcal I(F_n(x)))=F_n(x)]
\le\epsilon_d+\delta_d+2^{d-N}.
$$

**Proof.** From $\mathcal I$ construct a one-bit circuit that, retaining the classical input $y$, runs the inverter on a copy, coherently computes $F_n$ on its output, and accepts precisely if the computed word equals $y$. In the computational basis the check has exactly the proposed classical inversion-success probabilities; for a quantum inverter defer measurement of its output bits until after the reversible comparison, since the predicate is diagonal in those bits. The extra copying, reversible field computation, and comparison cost $\mathrm{poly}(n)$ gates and fresh zero ancillas. Fixed Toffoli simulation in Clifford+T is exact (Round XXIX). Thus the total budget is at most $S_d$ for large $n$. On a uniformly random $y$ the check accepts only if $y$ is in the range, so probability $\le q/2^N$. CFDA plus the domain change bounds the difference. This proves the claimed inequality. $\square$

The success bound is $2^{-\Omega(n^{1/4})}$ and the excluded circuit scale is $2^{\Omega(n^{2/3})}$, with constant factors in exponents due to padding and budget slack. This is subexponential, not a $2^{cn}$ time claim. It is negligible in the standard security parameter $n$, so this is a genuine ordinary uniform OWF secure against nonuniform quantum polynomial time if CFDA holds. It uses no 2025–26 theorem. In Impagliazzo's terminology it excludes Algorithmica, Heuristica and Pessiland insofar as those labels mean, respectively, easy NP, no hard samplable NP distribution, and average hardness but no OWFs; quantum analogues of these worlds require their own definitions. We do **not** conclude security for all distributions, public-key cryptography, or a classification of quantum complexity worlds from these labels.

## 2. A concrete samplable average-case NP problem

Define the uniform language $L$ on $m$-bit strings ($m$ large) by letting $d$ be the largest power of two at most $m/4$, $N=4d$, and accepting when the first $N$ bits are in the range of the total inverse-trace function on a $d$-bit affine seed. Ignore the remaining $m-N$ bits. The certificate is a $d$-bit seed; field generation and verification are polynomial-time, so $L\in\mathrm{NP}$ unconditionally. Treat finitely many small $m$ separately.

The following distribution $D_m$ is uniform polynomial-time samplable: flip a fair bit; in the first case choose a random affine seed and output its $N$ bits; in the second case output $N$ uniform bits. In both cases append independent uniform bits up to length $m$.

**Theorem 2 (average-case NP).** Under CFDA, for every classical or quantum decision circuit of size at most $S_d/2$,
$$
\Pr_{w\sim D_m}[C(w)=1_L(w)]\le
\frac12+\frac12(\epsilon_d+\delta_d+2^{d-N}).
$$

**Proof.** Average over the independent trailing bits; each fixed tail induces a size-budgeted tester on the first $N$ bits, so averaging preserves the CFDA bound. Put $a=\Pr[C=1\mid\text{generator}]$ and $b=\Pr[C=1\mid\text{uniform prefix}]$. The class label is certainly 1 in the first branch. In the uniform branch, prediction accuracy differs from $\Pr[C=0]=1-b$ by at most $\Pr[\text{uniform prefix in range}]\le2^{d-N}$. Thus accuracy is at most $(a+1-b+2^{d-N})/2$, and $|a-b|\le\epsilon_d+\delta_d$. $\square$

This is average-case decision hardness with an explicit input distribution and overwhelming-balance correction, not merely worst-case NP hardness or a worst-to-average reduction for all NP. The adversary cannot exploit a hidden distribution label, which is not part of its input.

## 3. Range recognition is hard; finding an absent word is not

The range-decision problem on the samplable mixture is hard by Theorem 2; but the total-search problem **Avoid** is different. For the fixed generator, nonuniform deterministic circuits can hardwire any absent $N$-bit word. Even for a varying supplied length-expanding generator with seed length $d<N$, uniformly sampling an output produces an absent word with probability at least $1-2^{d-N}$. That algorithm uses no test of membership. It is a bounded-error search algorithm, not a zero-error certificate.

Consequently the requested “nonuniform classical/quantum hardness of explicit range avoidance for $G_A$” as finding *any* missing word is false, unconditionally. One cannot count it as a new pillar. For fixed sources, even deterministic nonuniform range avoidance costs just $O(N)$ output wires/constants, regardless of how hard recognition is. For uniform, deterministic, varying-instance Avoid, CFDA supplies no direct lower bound.

There is also a sharp generic non-implication test. From any $\epsilon$-secure stretch generator $G$, construct $G'$ by replacing the word $0^N$, whenever it occurs, by the distinct word $1^N$. The range of $G'$ misses $0^N$ by construction. The probability of the modified event is at most $2^{-N}+\epsilon$, using the size-$O(N)$ equality test. Hence $G'$ is $(2\epsilon+2^{-N})$-secure against the original budget of tests, while a uniform algorithm always outputs a missing word. When security has a negligible or subexponential error margin this preserves that qualitative notion. It is a source transformation, not a claim that $G'$ remains an Artin–Schreier source. It disproves the proposed inference from the *ordinary PRG property* to hard fixed-generator Avoid even assuming the strong PRG exists.

**Proof complexity.** A proof of nonmembership is another problem: small classical/quantum distinguishers do not encompass nondeterministic proof verification with arbitrary independently supplied witnesses. The literature's demi-bit and proof-complexity generators use security against nondeterministic/co-nondeterministic tests, not merely our circuit discrepancy. We have no self-contained implication to superpolynomial Extended Frege, IPS, or p-bounded proof-system lower bounds. A deterministic short certificate for every absent word with a polynomial-time uniform search for it would be another assumption; CFDA does not provide either. Conversely an efficient certifier could reveal one easy absent word without compromising PRG security. Do not conflate hard membership, deterministic avoidance, and the inability to *prove* nonmembership.

## 4. Direct succinct pseudorandom phase states, and a marked multi-view theorem

Take $d$ a tower degree as in §1 (pad arbitrary security lengths), $r=\lfloor\sqrt d\rfloor$, $M=2^r$, and use $M$ binary-indexed poles. For a uniform affine key $x\in K_d$, let $b_x(i)$ be the inverse-trace bit with inverse-zero convention. Define the $r$-qubit pure state
$$
|\psi_x\rangle=M^{-1/2}\sum_{i=0}^{M-1}(-1)^{b_x(i)}|i\rangle.
$$
Given the key $x$, a uniform quantum circuit of $\mathrm{poly}(d)$ size prepares this state: Hadamards produce the superposition of indices, the coherent reversible Boolean field algorithm computes $b_x(i)$ (including the equality-to-zero branch), a controlled phase is applied, then the evaluation is uncomputed. The exponential classical string need not be generated. This random-access capability is important.

We first prove an information-theoretic calibration for independent fair signs $y$. Let $\rho_t$ be the averaged $t$-copy moment of $M^{-1/2}\sum_i(-1)^{y_i}|i\rangle$. On the symmetric subspace let $P$ project to normalized symmetrizations of tuples of $t$ distinct basis indices. For two ordered tuples $I,J$ the matrix element is $M^{-t}$ iff every index has even multiplicity in the concatenation of the tuples, and zero otherwise. If $I$ has $t$ distinct indices, the evenness condition forces $J$ to be a permutation of $I$. Hence the off-diagonal blocks between distinct-index and repeated-index components vanish, and the normalized moment on the former is exactly the uniform density on its $\binom Mt$ symmetric basis vectors. Its mass there is
$$
a=(M)_t/M^t=\prod_{j=0}^{t-1}(1-j/M).
$$
For comparison, the complex Haar moment is the normalized projector onto the full symmetric subspace, of dimension $\binom{M+t-1}t$. For a direct derivation, normalize independent complex Gaussian coordinates; their independent uniform phases annihilate cross terms between different occupation numbers, and their squared moduli have uniform-simplex distribution. The elementary simplex integral for occupation vector $(k_1,\ldots,k_M)$ of sum $t$ gives $\mathbb E\prod |z_i|^{2k_i}=\prod k_i!(M-1)!/(M+t-1)!$. Multiplying by the squared symmetrization coefficient $t!/\prod k_i!$ gives constant $1/\binom{M+t-1}t$. Its mass on $P$ is
$$
b=\binom Mt/\binom{M+t-1}t=\prod_{j=0}^{t-1}\frac{M-j}{M+j}.
$$
For $t\le M$, $1-a\le t(t-1)/(2M)$ and $1-b\le t(t-1)/M$ by the union/product bound. The two density matrices agree after normalization on the collision-free block and have no cross terms, so their trace distance is at most $\max(1-a,1-b)\le t(t-1)/M$ (bound the other block by its two positive traces). For $t>M$, use trivial distance bound one. This proves the finite, exact real-sign-to-complex-Haar comparison; no assumption about Haar unitary generation is needed.

Now suppose a quantum observer with $t$ copies and gate count $s$ distinguishes $|\psi_x\rangle$ from Haar. Construct a circuit on the **classical** $M$-bit vector $y$ preparing $t$ copies of its sign state and applying the observer. Each state can be prepared by Hadamards and the phase lookup $|i\rangle\mapsto(-1)^{y_i}|i\rangle$ using $O(M\,\mathrm{poly}(r))$ gates: for each public index, reversible equality to that index controls a phase with the corresponding classical bit. Hence the total budget is $s+O(tM\,\mathrm{poly}(r))$, including all lookup and clean ancillas. For $s\le S_d/2$ and $t=\mathrm{poly}(d)$ this is less than $S_d$ for large $d$. Apply CFDA to the $M$-bit vector, and replace the projective by the affine domain as before, now with $\delta_{d,M}$ using $M$ poles. The triangle inequality gives the quantitative conditional bound
$$
\mathrm{Adv}_{s,t}\le
\epsilon_d+\delta_{d,M}+t(t-1)/M .
$$
For $t=\mathrm{poly}(d)$, every term is negligible in $d$. Thus CFDA constructs explicit efficiently prepared post-quantum pseudorandom states (PRS) with $r=\Theta(\sqrt d)$ output qubits and $d$-bit key. This is a direct long-stretch random-access construction using classical field arithmetic; random-phase PRS ideas and existence from quantum-secure OWFs are classical prior work (Ji–Liu–Song, Crypto 2018). A generic long-output PRG computable in time polynomial in its *output length* need not have poly$(d)$ random-access evaluation, so this direct construction is not immediate for that weaker explicitness convention. It would also work for any suitably secure succinct random-access PRG; we do not claim PRS existence is uniquely implied by CFDA.

**Theorem 3 (marked multi-view security, with a single shared key).** Let $A_1,\dots,A_k$ be **arbitrarily chosen, disjoint** marked pole blocks of respective sizes $M_j=2^{r_j}$, with total size $N\le B_d$. For each block form the phase state using its own index register and the *same* uniform seed $x$ on the complement of all poles. Independently of how the blocks were publicly chosen, a joint quantum observer of gate count $s$ using $t_j$ copies of state $j$ has discrepancy from independent Haar states bounded by
$$
\epsilon_d+\sum_{j=1}^k \min(1,t_j(t_j-1)/M_j)
$$
provided $s+O(\sum_j t_j M_j\,\mathrm{poly}(r_j))\le S_d$. If the seed is instead affine uniform with arbitrary handling of all poles, add $\delta_{d,N}$.

**Proof.** Prepare all states from the single classical CFDA string of length $N$ by independent phase lookups. The observer plus preparations is exactly an allowed experiment. Under uniform bits, the distinct blocks are independent random sign states, so their joint moment is a tensor product of moments from the preceding proof. Replace each independent moment by Haar one at a time; tensoring by a density matrix preserves trace norm, yielding the bound. Coherent preparation from a key is polynomial in $d$ and the address circuit sizes when public pole/residue address evaluation is uniform polynomial time; for arbitrary public tables the statement is instead an observer-indistinguishability theorem, not an efficient state-generation assertion in seed length. $\square$

This is a geometry-specific **related-view** statement about every public disjoint collection of sites on the projective line, not merely one fixed generator prefix. Related-key Möbius maps $g_j$ may be applied to the same key: $f_i\circ g_j$ is still a nonconstant rational function with one simple pole, and the pole at $g_j^{-1}(a_i)$ is excluded. Thus the theorem applies verbatim when these pulled-back poles are mutually distinct, and fails in general at collisions (see configuration-separation.md). It does not assert independent states if their geometric inputs share a pole, nor full domain adaptive/coherent PRF security.

## 5. Public marked oracle game and adaptive boundary

For a fixed publicly specified list of distinct pole marks of length $N\le B_d$, the observer may have coherent **lookup access to indices in that list**, rather than receive the word explicitly. Each quantum XOR query on the index register can be simulated from the classical word using the equality-controlled reversible lookup above, costing $O(N\,\mathrm{poly}(\log N))$ gates, with ancilla uncomputation. Therefore an adversary of size $s$ and $t$ such queries is covered whenever $s+O(tN\,\mathrm{poly}(\log N))\le S_d$. The ideal oracle uses independent fair bits on the same list. This establishes finite-list coherent query security, but does not supply a coherent oracle at all $q+1$ possible poles.

There is also a clean restricted adaptive classical chosen-mark game. Fix a deterministic binary query-decision tree of depth $t$ in which each pole has a fixed mark globally, repeated queries are answered consistently, and all poles appearing anywhere in the entire tree number at most $B_d$. Draw the key on the complement of this union. Hardwire the tree and simulate it against the common classical source list, or implement its Boolean outcome by its truth-table branching circuit, with $O(2^t\mathrm{poly}(d))$ gates including comparisons. For $t\le \lfloor\sqrt d\rfloor$, this is within $S_d$ asymptotically; applying CFDA gives advantage at most $\epsilon_d$. If drawing an affine key with inverse-zero convention add $\delta_{d,N}$. If query choices include fresh random public coins, fix them and average only when the corresponding trees satisfy these conditions; no claim about arbitrary adaptive quantum queries or arbitrary mark changes at the same pole is justified. In particular unrestricted adaptivity with exponentially more possible poles is not implied by the fixed-configuration law.

## Primary-source boundary

- [Ji, Liu, Song, Pseudorandom Quantum States, Crypto 2018](https://eprint.iacr.org/2018/544): cryptographic PRS and random-phase constructions long precede this work. Our explicit real-sign moment and resource-counted marked multi-view proof are self-contained.
- [Corrigan-Gibbs and Wu, The Pseudorandomness of Legendre Symbols under the Quadratic-Residuosity Assumption, TCC 2025](https://people.eecs.berkeley.edu/~henrycg/pubs/legendre-qr/): stated conditional result uses a secret prime modulus and random public offsets; the abstract explicitly does not extend it to a public modulus. Neither it nor the classical digital explicit inversive generator correlation analysis is a theorem of all-configuration quantum security, public-field and at the CFDA scales.
- [Hardness of Range Avoidance and Proof Complexity Generators from Demi-Bits, ITCS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.html) defines the total-search Avoid problem, notes its trivial randomized solution, and studies stronger nondeterministic primitives. [Range Avoidance and Remote Point, ITCS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.79/LIPIcs.ITCS.2026.79.html) studies efficient deterministic avoidance for structured circuit classes. They do not contradict the elementary fixed-generator counterexample.
- [Unconditional Pseudorandomness Against Shallow Quantum Circuits, ITCS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.70/LIPIcs.ITCS.2026.70.html) treats restricted shallow observation of quantum objects; [Efficient Quantum Pseudorandomness from Hamiltonian Phase States, TQC 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TQC.2025.9) uses a separate Hamiltonian-phase hardness assumption. Neither is used as a proof input.
- [Function-like pseudorandom unitaries generate pseudorandom quantum processes, arXiv:2610.01038](https://arxiv.org/abs/2610.01038) distinguishes classical vs coherent label access and develops a stronger adaptive process model. Our fixed-list and distinct-pole multi-view result does not imply such adaptive-process pseudorandomness or pseudorandom unitaries. [Derivatives of Quantum Randomness, arXiv:2609.14626](https://arxiv.org/abs/2609.14626) is further evidence that state and unitary notions should not be equated; no reliance on its theorems.

Theorems 1 and 2, the single-block phase-state result, and Phase 1's NP/PIT reductions are fundamentally PRG mechanisms. The uniform marked multi-view law and the geometric collision/configuration constraints are the new *specific* content. No logical independence from cryptographic hypotheses is claimed.

## 7. A stronger, rigorously different interface: arbitrary one-bit linear key leakage

The all-configuration quantifier supplies a concrete conditional property which a single ordinary PRG property **does not** imply at the sampler level.

Let $A$ be any configuration of $N$ finite poles with $N+1\le B_d$; use the total inverse-zero convention on a uniform affine key $x\in K$. For *any* public nonzero $u\in K$, the extra mark $ux$ has its single pole at infinity, distinct from all original poles. CFDA applied to the augmented configuration states that
$$
(G_A(x),\,\operatorname{Tr}(ux))
$$
is indistinguishable from $U_{N+1}$ with advantage at most $\epsilon_d+N/q$, because the augmented good domain is exactly $K\setminus A$ and our uniformly sampled affine key omits no points. No conditioning on a hidden key property is smuggled into CFDA; this is one allowed extra mark.

The bit $\operatorname{Tr}(ux)$ is exactly fair under affine uniform $x$. For either fixed value $b$, and any size-budgeted tester of $G_A(x)$ (leaving a constant gate overhead), test the joint event consisting of its acceptance AND $\operatorname{Tr}(ux)=b$. Dividing the two joint expectations by $1/2$ proves
$$
|\mathbb E[h(G_A(x))\mid\operatorname{Tr}(ux)=b]-\mathbb E_{U_N}h|
\le2(\epsilon_d+N/q).
$$
Hence every finite-pole source has adversarial **one-bit linear key-leakage resilience**, uniformly in the choice of nonzero linear functional and in the original configuration. Inverting with this leakage remains hard: the joint-input verifier from §1 can check both the candidate seed's generated word and its supplied linear bit, and on uniform word/bit it succeeds only on the joint range of size $\le q$, giving success $\le\epsilon_d+N/q+2^{d-N-1}$ after the same size overhead. This is computational, conditional security, not an information-theoretic independence assertion.

More generally, publicly chosen distinct simple-pole leakage marks disjoint from the target marks can all be included in the union, with total pole count $\le B_d$. The corresponding joint observation law holds; full-rank affine projections of the leakage vector preserve uniformity. Conditioning on a particular $k$-bit leakage vector of positive probability degrades the bound by the reciprocal of that probability, so fixed or slowly growing leakage has a controlled error, but arbitrary many linear functionals at the *same* infinity pole cannot be appended. See the repeated-pole full-monodromy counterexample.

**Strict sampler-level separation.** Suppose a fixed sampler $G$ is a secure PRG. The different sampler $G'(b,x)=(b,G(x))$ on an independent fair seed bit $b$ followed by its original seed is also an ordinary PRG (a distinguisher can fix $b$ and average; no security loss except trivial wiring). Yet given linear leakage of the first seed bit, its first output bit equals that leakage with certainty, distinguished from independent uniform by exactly $1/2$. Thus ordinary fixed-source PRG security alone does not imply the above leakage interface, even for one allowed linear bit. This is a genuine unconditional source-model separation conditional only on the existence of some secure source, not a proof of logical independence of concrete CFDA from a particular related-key or leakage-resilient PRF hypothesis. Such hypotheses are a more appropriate comparator than a bare PRG.
