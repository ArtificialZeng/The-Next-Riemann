# The conditional complexity pillars

All results in this file are conditional on CFDA exactly as stated, except elementary auxiliary reductions. Neither circuit lower bounds nor PIT derandomization is smuggled into the hypothesis. We give a fixed finite-field representation for each output length and use only elementary algorithms. In particular no 2025–26 theorem is a load-bearing input.

## 1. Uniform geometric range and NP outside P/poly and BQP

For integer $N\ge16$, choose $d=(\lceil\log_2N\rceil)^2$, a monic irreducible binary polynomial $P$ of degree $d$, and represent $K=\mathbb F_2[T]/P$. The choice of $P$ is public; use the lexicographically first one for deterministic enumeration below. Let $a_i$ be the distinct field elements represented by the binary expansions of $i-1$, $1\le i\le N$, and $f_i(x)=1/(x-a_i)$. At infinity set all $f_i(\infty)=0$. Denote the range by $R_{N,P}$. Its cardinality is at most $2^d+1$, including infinity, even if the generator is not injective. For $N\to\infty$,
$$
 \operatorname{Unif}(\mathbb F_2^N)(R_{N,P})\le (2^d+1)2^{-N}\to0,
 \quad \mu_A(R_{N,P})=1.
$$

Define a single language $L$ of encodings $(1^N,P,y)$ with $N\ge16$, $P$ monic irreducible binary degree $d$ as above, and $y\in R_{N,P}$. The integer convention makes the verifier exact and meets $N\le 2^{\sqrt d}$. Check irreducibility by computing $T^{2^d}\bmod P=T$ and $\gcd(T^{2^{d/r}}-T,P)=1$ for each prime divisor $r\mid d$. This is the elementary finite-field irreducibility criterion, proved by the facts that $T^{2^m}-T$ has exactly the elements of $\mathbb F_{2^m}$ as simple roots and an irreducible factor of degree $s$ divides it iff $s\mid m$. Trial division of $d=O(\log^2N)$ and modular squaring suffice. A certificate is either the infinity flag or the $d$-bit point $x$ not at a pole. Inversion is Euclid or exponentiation, trace is $d$ squarings and additions, so the verifier is uniform polynomial-time in input length. Thus $L\in\mathrm{NP}$. We do not require a polynomial-time algorithm for selecting the lexicographically first $P$.

Assume $L$ has polynomial-size Boolean circuits. Fix a valid $P$ at each $N$, hardwire $1^N,P$, and obtain a Boolean range indicator on $N$ bits of size $N^{O(1)}$. Its exact reversible simulation uses polynomially many Clifford+T gates (AND via Toffoli with clean target, XOR via CNOT, NOT via X; Toffoli has a fixed exact Clifford+T decomposition; retaining all work bits is allowed). To see the exact decomposition without an external theorem, on Boolean $a,b,c$,
$$
 4abc=a+b+c-(a\oplus b)-(a\oplus c)-(b\oplus c)+(a\oplus b\oplus c).
$$
Compute the indicated parities into ancillas, apply T to the positive terms and inverse T to the negative ones, uncompute the parities. The net phase is $e^{i\pi abc}$ (CCZ), conjugate the target by H to get Toffoli. The identity follows by expanding the XOR polys on bits, or checking the eight inputs. For large $N$, its gate count is below $2^{d^{2/3}}$ because $d^{2/3}\asymp(\log N)^{4/3}$. Its discrepancy is at least $1-(2^d+1)2^{-N}$, whereas CFDA requires $2^{-d^{1/4}}\to0$. Contradiction. Hence
$$
 \mathrm{NP}\not\subseteq\mathrm{P/poly},\qquad \mathrm P\ne\mathrm{NP}.
$$
The same proof excludes polynomial-size nonuniform bounded-error quantum circuits for $L$: on the sparse support the acceptance probability is at least $2/3$, off it at most $1/3$. Consequently the uniform acceptance is at most $1/3+(2/3)(2^d+1)2^{-N}$, so the gap tends to at least $1/3$. Uniform BQP is a subclass of these circuits in the standard finite universal gate model (deferred measurement and polynomial-accuracy gate compilation, or define BQP directly using Clifford+T). Therefore
$$
 \mathrm{NP}\not\subseteq\mathrm{BQP}
$$
as well. This does **not** prove Quantum PCP, NLTS, or a gap amplification theorem.

The quantitative form even excludes exact range recognizers at the published budget $2^{d^{2/3}}$ up to the fixed reversible compilation constant. This is a concrete explicit promise-free range language, not an unspecified counting lower bound.

## 2. A deterministic seed-enumeration theorem

Suppose a randomized uniform machine on inputs of length $n$ runs in $\mathrm{poly}(n)$ time using $m(n)$ random bits. Choose $N=\max(16,n,m(n))$, $d=(\lceil\log_2N\rceil)^2$, and the fixed configuration above. For each fixed input, the machine's output bit is a Boolean circuit of size $\mathrm{poly}(N)$ on $N$ bits (ignore unused bits). Choose the lexicographically first monic irreducible polynomial of degree $d$ by exhaustive search among $2^d$ candidates, using the criterion in §1. At least one exists by the elementary finite-field construction. This costs $2^{O(d)}$ bit operations. Enumerate all $x\in U$ exactly, including infinity. For all sufficiently large $N$, CFDA bounds the difference between the true acceptance probability and the empirical average on these $Q$ points by $2^{-d^{1/4}}<1/12$. Run the machine once per point with the generated $N$-bit string.

The deterministic running time is
$$
 2^{O(d)}\mathrm{poly}(N)=2^{O((\log n)^2)}.
$$
For a bounded-error language, majority preserves the usual $2/3$ vs $1/3$ gap. For a one-sided machine, take existential acceptance across the list: a zero acceptance probability stays zero exactly, and a probability at least $2/3$ stays positive. The finitely many small lengths can be handled by full enumeration, preserving the asymptotic time guarantee. In particular
$$
 \mathrm{BPP}\subseteq\mathrm{DTIME}(2^{O(\log^2 n)}),\quad
 \mathrm{RP}\subseteq\mathrm{DTIME}(2^{O(\log^2 n)}).
$$
The constant in $O(\cdot)$ depends on the original machine. This is quasipolynomial, **not** BPP=P, and seed enumeration is not a simulation of a general BQP algorithm.

## 3. General integer PIT: explicit bit-complexity proof

We include the randomized algorithm so that the reduction does not simply cite derandomization folklore. Let a division-free arithmetic circuit over $\mathbb Z$ with binary-encoded integer constants have input bit length at most $n$, at most $n$ gates and variables, and constant magnitudes $\le2^n$. Its output polynomial $F$ satisfies $\deg F\le2^n$. Let $L(F)$ denote the sum of absolute values of its integer coefficients, with $1$ substituted when it is zero. For addition/subtraction $L(F\pm H)\le L(F)+L(H)$; for multiplication $L(FH)\le L(F)L(H)$. Inductively $\log_2\max(1,L(F))\le(n+1)2^n$. Thus any nonzero coefficient $c$ has at most $(n+1)2^n$ distinct prime divisors.

Use $B=10(n+1)$, $M=2^B$. Sample $b\in[0,M-1]$ uniformly from $B$ random bits, and take modulus $b$ if $b\ge2$ (otherwise reject this trial). Evaluate modulo $b$ at independent $B$-bit random integers $z_i$ reduced modulo $b$. Accept nonzero iff the modular result is nonzero. No primality test is required. There is no false positive for $F=0$. An elementary prime count suffices. For even $M=2t$, $\binom{2t}{t}\ge 2^{2t}/(2t+1)$ since the central binomial coefficient is the largest of the $2t+1$ terms. The exponent of any prime $p$ in this binomial coefficient is at most $\lfloor\log_p M\rfloor$, by the factorial valuation formula (each summand $\lfloor 2t/p^j\rfloor-2\lfloor t/p^j\rfloor$ is 0 or 1). Hence
$$
 \pi(M) B \ge \log_2\binom{M}{M/2}\ge M-\log_2(M+1).
$$
Discard the primes below $\sqrt M$ (at most $\sqrt M$), the endpoint $M$, and the at most $(n+1)2^n$ bad divisors of $c$. For all sufficiently large $n$, at least $M/(2B)$ good primes remain. Conditional on such a prime $p$, $F\bmod p\ne0$ and each coordinate atom has probability at most $\lceil M/p\rceil/M\le2/p$. By the elementary Schwartz–Zippel induction, the chance of a root is $\le2\deg F/p\ll 2^n/\sqrt M$. For completeness, write $F=\sum_{j=0}^r F_j z_k^j$ in the last variable; the leading coefficient vanishes with probability at most $2(\deg F-r)/p$ by induction, and otherwise at most $r$ roots contribute $2r/p$. A constant nonzero polynomial has no roots. A trial detects a nonzero polynomial with probability $\ge1/(4B)$. Repeating $O(B)$ times independently makes the probability at least $2/3$. All modulus operations use $O(B)$ bits even for intermediate huge integer coefficients.

This is a polynomial-time one-sided randomized Boolean experiment using $O(n^3)$ random bits. Apply §2 to that very experiment: the identical finite-field geometric list gives a deterministic quasipolynomial-time decision for arbitrary integer PIT (no degree promise, provided circuit is division-free), including the white-box problem and black-box evaluation model when the size and coefficient bounds are supplied. The ingredients are elementary arithmetic, the elementary binomial prime count, and CFDA; no 2026 theorem is involved.

A corresponding proof for any fixed finite field uses a degree $B=O(n)$ extension with $|\mathbb F|^B>4\cdot2^n$. Sample monic degree $B$ polynomials uniformly, test irreducibility as in §1 with the field size replacing 2, and evaluate at independent uniform extension elements if irreducible. The number of monic irreducibles is $\frac1B\sum_{r\mid B}\mu(r)|\mathbb F|^{B/r}\ge|\mathbb F|^B/(2B)$ for large $B$: count elements of exact extension degree by inclusion-exclusion over proper subfields and divide by $B$. For non-binary field alphabets use binary rejection sampling, truncating each rejection at a polynomial cap to make worst-case time polynomial and losing at most $1/12$ in total success probability (or use near-uniform fixed-length binary reductions). Ordinary Schwartz–Zippel bounds the conditional failure by $1/4$. Repeat and apply §2. Thus CFDA implies a single deterministic quasipolynomial regime for integer and fixed finite-field PIT.

**This is the second principal open pillar**, independent as a research objective from range recognition; it is not asserted logically independent of circuit lower bounds. Quasipolynomial integer PIT was already a conditional output of QLPE in the portfolio, but here the mechanism is entirely different and also addresses Boolean and quantum circuit complexity.

## 4. Extra explicit algebraic witness family over every fixed finite field

We do not count VP vs VNP as a still-unresolved second pillar: the November 23–24, 2026 OpenAI and Anthropic manuscripts announce VP≠VNP over all fields, including Lean formalizations. We have not independently audited those new proofs. The following elementary reduction is given because it supplies a different **specific witness family** tied to the same geometric range.

Fix a finite field $F$ of characteristic $p$. Include a $d+1$-bit seed representation for the point, using a unique infinity token (reject other flag-plus-seed combinations), and let $m=d+1$. For each output $y$, let $W_y\subseteq\{0,1\}^m$ be its valid witness set for the fixed generator. Introduce $r$ rows of a binary matrix $A$ and an $r$-bit target $b$, with $1\le r\le m+1$. A polynomial-size Boolean circuit checks the point witness and $A x=b$ over $\mathbb F_2$. Regard its input and gate-wire variables as formal variables over $F$. For each Boolean gate $z=g(u,v)$, the constant-degree polynomial factor
$$
 E_g(u,v,z)=\sum_{a,c\in\{0,1\}}
     I_a(u)I_c(v)I_{g(a,c)}(z),\qquad
 I_0(u)=1-u,\ I_1(u)=u,
$$
is 1 iff the gate equation holds on Boolean inputs, 0 otherwise, in every characteristic. Multiply all gate factors, including the output acceptance factor. The product has polynomial degree and polynomial arithmetic circuit size; all witnesses and auxiliary wires are Boolean-summed. For fixed Boolean $y,A,b$, the resulting polynomial evaluates to
$$
 H_{N,r}(y,A,b)=\#\{x\in W_y:Ax=b\}\quad\bmod p.
$$
Uniqueness of each internal wire assignment proves this identity exactly. The polynomial family is in VNP by its defining Boolean-sum presentation. For a single family with variable $r$, use all $m+1$ row slots and include a unary Boolean mask selecting the first $r$ rows, or pad a fixed-size verifier and take the finitely many $r$-specializations. This keeps the variable count, witness count and degree polynomial in $N$. Nonuniform fixed public $P$ is allowed in VNP. No claim about exponential-degree Boolean normal-form lifting is used.

If these polynomials were in VP over $F$, evaluation at Boolean inputs would be by polynomial-size Boolean circuits, because fixed finite-field additions/multiplications have constant-size bit implementations. We show this would decide the range by polynomial-size deterministic circuits, despite possible mod-$p$ cancellation.

If $M_y=|W_y|>0$, take $r=\lceil\log_2M_y\rceil+1$, which lies in $[1,m+1]$. For uniformly independent $A,b$, the indicators $1_{Ax=b}$ for distinct seeds have means $2^{-r}$ and pairwise-independent joint means $2^{-2r}$ (for $x\ne x'$, the linear equation $A(x-x')=0$ has probability $2^{-r}$ and the target independently agrees with $Ax$ with probability $2^{-r}$). For $Z=\#\{x\in W_y:Ax=b\}$, $\lambda=\mathbb E Z\in[1/4,1/2]$, and
$$
 \mathbb P(Z=1)\ge\mathbb E Z-\mathbb E[Z(Z-1)]
 \ge\lambda-\lambda^2\ge 3/16.
$$
The first inequality is pointwise $1_{Z=1}\ge Z-Z(Z-1)$ for every nonnegative integer $Z$. When $Z=1$, the field count is the nonzero unit irrespective of $p$. For a nonmember, all counts are zero.

Construct a Boolean circuit that ORs the nonzero outputs over all $r\in[1,m+1]$, using $10(N+1)$ independent hashes per $r$. For each member, the chance all trials fail is at most $(13/16)^{10(N+1)}<2^{-N-1}$, since $(13/16)^{10}<1/2$. A union bound over the at most $2^N$ possible $y$ shows there exists a fixed hash list with zero errors on all inputs. This is a legitimate nonuniform circuit of polynomial size, contradicting §1. Thus the geometric count polynomial family is not in VP over any fixed finite field under CFDA, even though its verifier has polynomial size and its coefficients are defined by a bounded-degree Boolean-sum circuit. This is the usual isolation mechanism behind the classical finite-field complexity implication, re-proved for these particular witnesses. It does not assert a characteristic-zero lower bound with arbitrary rational or complex unit-cost constants. In characteristic 2 the permanent equals the determinant, so we never claim their separation there.

## 5. Conditional implication tree and limits

CFDA -> geometric range circuit lower bound -> NP not in P/poly, in particular P != NP.
CFDA -> quantum geometric range lower bound -> NP not in BQP.
CFDA -> all polynomial-randomness experiments approximated by a single quasipolynomial list -> deterministic general integer/finite-field PIT (and BPP in quasipolynomial deterministic time).
CFDA -> same range lower bound + explicit isolation polynomial -> specific VNP family outside VP over every fixed finite field.

All arrows have been proved above under the single CFDA axiom. Neither a formal proof of CFDA nor an implication to NP != coNP, Quantum PCP, BPP=P or characteristic-zero unrestricted VP/VNP is claimed. The hard source is classical; quantum experiments are part of the one observable filtration, not a claim about continuum physics or entanglement phase classification.
