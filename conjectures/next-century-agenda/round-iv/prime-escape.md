# Original — The Quadratic Logarithmic Prime-Escape Conjecture (QLPE)

**Date: 26 December 2026 UTC. Origin: Original proposed quantitative law, built on the Shub–Smale, Cheng and Zhang research programs. Rating: SSS* nomination for potential reach, provisional.** This is a conjecture, not a proof or an independently certified Millennium-scale problem. We know of no previous statement with this exact dyadic density and logarithmic exponent; this focused prior-art review is not a guarantee of priority.

## 1. The conjecture

Let τ(N) be the smallest number of arithmetic gates +, −, × needed to construct integer N from the constant 1, with reuse and no division. For real X≥2 let

$$
P_N(X)=\frac{|\{p\text{ prime}: X\le p\le2X,\ p\mid N\}|}{|\{p\text{ prime}: X\le p\le2X\}|}.
$$

**Quadratic Logarithmic Prime Escape.** For every ε>0, there exists C_ε>0 such that, for all integers N≠0 with τ(N)≤s and all real

$$
X\ge \exp\!\big(C_\varepsilon(\log(s+2))^{2+\varepsilon}\big),
\qquad
P_N(X)\le\tfrac12.
$$

All logarithms in this statement are natural. The quantifiers on the dyadic interval are universal, not merely existence of one favorable interval. All primes in the interval are counted equally. No efficient algorithm to factor N is claimed. N may have doubly exponential numerical size in its circuit description.

Equivalently, define E(s) as the supremum of {2} and all X≥2 for which a nonzero output of a length ≤s circuit has P_N(X)>1/2. The conjecture is a uniform upper bound log E(s)≤(log s)^{2+o(1)} in the usual exponent sense (with the stated epsilon constants). The recent conditional construction below motivates the exponent 2. It is not asserted to establish the sharp constant or loglog correction.

## 2. Unconditional ceiling and recent lower barriers

Starting with 1, induction gives log max(2,|N|)≤2^s log 2 up to a harmless absolute factor. If more than half the primes in [X,2X] divide N, the product of those distinct primes divides N. The prime number theorem gives a lower bound c X on the logarithm of that product for all sufficiently large X. Hence E(s)≤C·2^s unconditionally. This classical height argument is exponentially weaker on the log scale than QLPE.

**A tempting stronger version is false if the recent unconditional manuscript is correct.** One might ask for prime escape once X exceeds a fixed polynomial in s. However Liang Zhang's [October 20 2026 preprint, arXiv:2610.28338](https://arxiv.org/abs/2610.28338) constructs for all sufficiently large n positive multiples of n! of arithmetic gate complexity

$$
\tau(m_n n!)\le \exp\!\left(O((\log n)^{2/3}(\log\log n)^{1/3})\right).
$$

Its circuit convention allows 1 and 2 freely, which costs only one extra gate in ours. Because every prime ≤n divides m_n n!, the interval [n/3,2n/3] has prime-divisor density 1. The bound on τ is subpolynomial in n, so the polynomial-in-s threshold fails for any fixed exponent (subject to validation of that preprint). More quantitatively, for any fixed α<3/2, choosing n near exp((log s)^α) gives an admissible size-≤s circuit for all sufficiently large s, from the stated upper bound. Thus log E(s)≥(log s)^{3/2−o(1)} in exponent sense.

Zhang's [October 27 2026 preprint, arXiv:2610.36588](https://arxiv.org/abs/2610.36588) improves the construction under the hypothesis of a fixed zero-free strip Re z>1−δ for the zeta function (δ>0), giving

$$
\tau(m_n n!)\le \exp\!\left(O(\sqrt{\log n\log\log n})\right).
$$

This yields log E(s)≥(log s)^{2−o(1)} under those stated inputs: choose any fixed α<2 in the same inversion argument. The Riemann hypothesis implies the required strip, but the November RH announcement and the two October manuscripts have their own verification status; the lower bound here is explicitly conditional on the relevant mathematical statements. The earlier [Cheng 2004 conditional result](https://www.sciencedirect.com/science/article/pii/S0304397504004062) likewise motivates the scale. These are not results of the present project.

The quantitative upper and lower scales nearly match in logarithmic exponent if QLPE and the zero-free-strip construction hold. QLPE's upper bound is the genuinely unproved direction and concerns **all** circuit-generated integers and **every** interval, not only factorial multiples.

## 3. Conditional theorem: quasipolynomial deterministic integer polynomial identity testing

First, exact zero testing for a constant-only integer circuit of s gates would be deterministic quasipolynomial time: choose an integer threshold X of the stated size (for a fixed rational ε>0 and sufficiently large integer constants hardcoded in the algorithm), enumerate primes in [X,2X], evaluate each gate modulo p, and declare nonzero if any residue is nonzero. Standard deterministic primality testing, or even enumerating/sieving up to 2X, stays within exp(O((log(s+2))^{2+ε})) time times a polynomial in s and log X. Zero always produces zero; QLPE guarantees detection otherwise. No huge output integer is materialized.

Second, reduce general integer polynomial identity testing to this integer zero test without bounding formal degree polynomially. Consider a division-free circuit of size s in m used variables, with constant-free inputs; binary-encoded integer coefficients can be built in a number of gates linear in their bit length, so include this cost in s. We may assume m=O(s+1), using only the variables that occur. Its degree D is at most 2^s, and its coefficient ℓ¹ norm H is at most 2^{2^s} (increase s by a fixed amount if needed). These follow by induction using the degree bound for products and the ℓ¹ triangle and submultiplicative inequalities.

Set B=2^{2^{s+2}}, and use the Kronecker substitution

$$
x_i=B^{(D+1)^{i-1}},\quad 1\le i\le m,
$$

where one may take D=2^s rather than compute the actual degree. Distinct monomials of individual degree ≤D map to distinct exponents in base D+1. For a nonzero polynomial, its largest resulting exponent k has nonzero integer coefficient; lower terms have total absolute value ≤ H B^{k-1}< B^k if k≥1, so cannot cancel it. When k=0 the output is a nonzero integer constant. Thus the substituted integer is nonzero iff the polynomial is nonzero.

B is constructed by s+O(1) repeated squarings, and x_{i+1}=x_i^{D+1} by O(s) gates of binary exponentiation. The total circuit size is O((s+1)^2). Consequently QLPE entails the bound exp(O_ε((log(s+2))^{2+ε})) on deterministic bit-time identity testing for integer polynomial arithmetic circuits of unrestricted formal degree and coefficient heights. It is a white-box test; it does not assert deterministic polynomial time or black-box hitting sets over arbitrary unencoded complex constants.

In fact, for any finite family of nonzero circuit outputs with total gate count S, their product has circuit complexity at most S plus the number of factors. QLPE applied to the product gives **a common half of the primes in every qualifying dyadic interval** that preserve all nonzero outputs at once. For rational circuits, numerator/denominator pairs can be tracked using division-free integer circuits by the usual fraction operations, and polynomial validity of denominators checked by the same test after the substitution. This is a robust characteristic-transfer principle for finite symbolic computations, not merely isolated yes/no PIT.

A further finite consequence is a universal nonuniform modular hitting set: there are at most exp(O(s log(s+2))) constant-free circuits of length ≤s, since each gate chooses an operation and two earlier indices. Sample K=O(s log(s+2)) primes independently and uniformly in a qualifying interval. For each circuit with a nonzero output, the probability every sampled prime divides the output is ≤2^{-K}. The union bound proves that K such primes, each with O_ε((log(s+2))^{2+ε}) bits, can simultaneously hit every nonzero output of a size-≤s circuit. This compact certificate family is existential, not a uniform polynomial-time construction.

## 4. Conditional theorem: complex algebraic P versus NP

If N is a nonzero multiple of n!, every prime in [n/3,2n/3] divides N. QLPE implies

$$
\log(n/3)<C_\varepsilon(\log(\tau(N)+2))^{2+\varepsilon}
$$

for large n, hence for every ε>0 there is c_ε>0 with

$$
\tau(N)+2\ge \exp\!\left(c_\varepsilon(\log n)^{1/(2+\varepsilon)}\right).
$$

No sequence of nonzero factorial multiples could have complexity polynomial in log n. The classical theorem of Shub and Smale (see [Blum–Cucker–Shub–Smale, Chapter 6](https://janos.cs.technion.ac.il/COURSES/238900-13/Papers-1/BCSS-chapter6.pdf) and [Shub–Smale, On the intractability of Hilbert's Nullstellensatz](https://janos.cs.technion.ac.il/COURSES/238900-13/Papers-1/ShubSmale-pap97.pdf)) then gives

$$
P_{\mathbb C}\ne NP_{\mathbb C}
$$

in the Blum–Shub–Smale computational model over the complex numbers. This is not Boolean P≠NP. In particular, the [2026 Bürgisser comparison theorem](https://arxiv.org/abs/2606.25121) distinguishes BSS separation from the Valiant VP/VNP question and proves a specified forward implication. The recent VP/VNP separation manuscripts do not by themselves supply the BSS reverse implication. The underlying factorial-hardness criterion is classical; QLPE would establish a much more precise sufficient arithmetic law.

There is a related consecutive-root consequence. If a nonzero integer univariate polynomial of gate complexity s vanishes on L consecutive integers, it vanishes on every residue class modulo each prime ≤L (every such class occurs in the interval). Evaluate at the single integer B above, which is nonzero by domination. Every prime ≤L divides f(B), a nonzero integer of O(s+1) gate complexity. The same inequality gives L≤exp(O_ε((log(s+2))^{2+ε})). This concerns consecutive roots, not arbitrary integer roots, and does not prove the full polynomial Shub–Smale τ-conjecture.

## 5. Red team and assessment

The naive polynomial scale was rejected, not hidden. The unconditional and conditional 2026 factorial constructions are precisely why the new exponent is close to quadratic. A new construction of short circuits divisible by most primes in any window at log X=(log s)^{2+η} for some η>0 would refute QLPE even without full factorial divisibility.

Closest established questions: factorial ultimate complexity, the τ integer-root conjecture, small-prime modular identity testing, and algebraic P vs NP. [December 16 2026 restricted depth-four PIT](https://eccc.weizmann.ac.il/report/2026/377/) and [December low-degree subexponential PIT/Exact Matching](https://arxiv.org/abs/2612.04427) are not universal logarithmic prime-density bounds. No current proof of QLPE or direct counterexample at its quadratic scale was located. The precise universal dyadic law with sharp candidate exponent is the proposed original increment.

**Why SSS* potential rather than a paper-size problem:** it predicts an exact arithmetic obstruction to information compression in all integer arithmetic circuits, beyond a single sequence of factorials. A proof would simultaneously settle a major algebraic complexity separation, deliver general quasipolynomial symbolic derandomization and reveal the near-optimal characteristic-escape scale. These are logically mapped consequences, not solved results. We nominate this as the strongest new SSS-potential original this round, while leaving external evaluation, prior-art certainty and proof entirely open.

**First milestone:** for arbitrary circuits obtain any nontrivial uniform dyadic escape bound of the form exp((log s)^c), or construct prime-rich circuits violating this regime. A proof only for monotone circuits, only for one favorable interval, or only for factorial multiples does not suffice.
