# Final C3 adjudication: exact Möbius-related-key equivalence and a geometric information-loss theorem

**Round XXXI / Campaign II Phase 3.** We explicitly formulate the strongest natural fixed-source comparator. The core CFDA statement is an exact related-view security assertion in geometric language; it is not logically independent of an ability to secure that very primitive. The equivalence below neither assumes nor proves that the primitive is secure. This closes the architectural anti-collapse question honestly.

## 1. Resource and error conventions

Retain the binary core unchanged from XXIX:
$$
q=2^d,\quad B_d=\lfloor2^{\sqrt d}\rfloor,\quad
S_d=\lfloor2^{d^{2/3}}\rfloor,\quad
\epsilon_d=2^{-d^{1/4}}.
$$
Write $P=\mathbb P^1(K)$ for $K=\mathbb F_q$. The real marked source associated to an ordered list of $N\le B_d$ distinct poles uses a uniform $x$ on $P\setminus A$ and produces one trace bit per nonconstant simple-pole mark. The reference is $N$ independent fair bits. The observer receives a single classical word in basis registers and is a nonuniform Clifford+T circuit of size at most $S_d$ with clean zero ancillas and one final basis measurement. At most $O(S_d)$ extra wires can be used, since a used wire must be incident to a counted gate. Input relabeling and bit-complement literals are free as in XXIX; allowing a fixed extra bit-flip layer instead gives an $O(N)$ budget loss. All public configuration descriptions may be hardwired; this is a worst-configuration statement, not an average over randomly chosen offsets.

Define the core maximum
$$
D_{\mathrm{CFDA}}(d,N,S)=
\sup_{A,\,h\in\mathcal E_{N,S}}|\mathbb E_{\mu_A}h-\mathbb E_{U_N}h|.
$$
The axiom is $D_{\mathrm{CFDA}}\le\epsilon_d$ at the specified scales for all sufficiently large $d$.

## 2. Exact reduction in both directions

Use a single public one-bit inverse-trace primitive $b(z)=\operatorname{Tr}_{K/\mathbb F_2}(1/z)$ for $z\in K^\times$, with $b(\infty)=0$ and arbitrary totalization at $z=0$, say zero. Consider the following **distinct-zero Möbius related-key game**. This name describes the precisely specified comparator here; it does not assert an identical pre-existing published definition.

The adversary chooses an ordered list $g_1,\ldots,g_N\in\mathrm{PGL}_2(K)$ for which the preimages $a_i=g_i^{-1}(0)$ are mutually distinct. It receives the classical bits
$$
(b(g_i(x)))_{i=1}^N
$$
for a common uniformly sampled key $x\in P\setminus\{a_1,\dots,a_N\}$. In the ideal experiment the bits are independent uniform. Use exactly the same circuit class and public parameter convention. Denote the optimum advantage by $D_{\mathrm{RKA,safe}}(d,N,S)$.

**Theorem 1 (exact comparator equivalence).**
$$
\boxed{D_{\mathrm{CFDA}}(d,N,S)=D_{\mathrm{RKA,safe}}(d,N,S).}
$$

**Proof.** Each finite marked pole has a rational function $f_i(x)=c_i/(x-a_i)+e_i$, $c_i\ne0$, for which $g_i(x)=(x-a_i)/c_i$ realizes the inverse term exactly on the good domain. An infinity mark has $f_i(x)=c_i x+e_i$; use $g_i(x)=1/(c_i x)$. In both cases $\operatorname{Tr}(e_i)$ is a fixed bit flip, which preserves the uniform law and the observation class. Conversely for any $g(x)=(A x+B)/(C x+D)$ with $AD-BC\ne0$, $1/g$ is a rational function with exactly one simple pole $g^{-1}(0)$ and is of precisely the permitted form. At a good point where $g(x)=\infty$ the reciprocal is zero, consistently with the convention. The key domains are identical. Thus every source/test pair in either maximum is represented in the other, with no error or resource loss under the core conventions. $\square$

This is stronger than the previously established implication to a related-view security result. It identifies exactly the open conjecture's cryptographic content.

### Usual unconditioned keys and random-function ideals

If the real game samples uniformly from all $P$, using the zero totalization at the bad points, the real law differs in total variation from the safe law by at most $N/(q+1)$. This is independent of the test circuit.

In a conventional nonadaptive related-key experiment for the *same* one-bit function with a singleton message domain, an ideal random family returns the same bit whenever two derived keys coincide, rather than automatically treating them as independent. For distinct $g_i,g_j$, equality $g_i(x)=g_j(x)$ means $x$ is fixed by the nonidentity Möbius map $g_j^{-1}g_i$. It has at most two rational fixed points (solve its quadratic projective fixed-point equation). With uniform key, a union bound gives collision probability at most $2\binom N2/(q+1)$; for the safe key domain replace the denominator by $q+1-N$. Conditional on no collision, independent random per-key bits are exactly independent fair bits for the list. Coupling yields, for the unconditioned random-per-key ideal,
$$
|D_{\mathrm{RKA,ordinary}}-D_{\mathrm{CFDA}}|
\le \frac{N+2\binom N2}{q+1}.
$$
If the game fixes the pole-excluded domain, omit the first term and use its size in the collision term. For $N\le B_d$ the upper bound is at most $2^{-d+2\sqrt d+O(1)}=o(\epsilon_d)$. We do **not** silently identify an exact sharp numerical inequality at equality of error constants; the safe-domain theorem is literal, the ordinary-game theorem has the stated additive slack.

### Why the qualifier “distinct-zero” cannot be dropped

Three different transformations can have the same pole: take $g_j(x)=(x-a)/c_j$ with nonzero distinct $c_1,c_2$ and $c_3=c_1+c_2$. For every good key, $b(g_1(x))+b(g_2(x))+b(g_3(x))=0$ in $\mathbb F_2$, yet these are typically three distinct derived keys (they can coincide only at exceptional points). A single XOR test distinguishes from independent random bits by $1/2$; the collision-corrected ideal changes only by $O(1/q)$. Here the arbitrary Möbius related-key hypothesis would be **false** even at constant length.

Round XXX proved a stronger nonlinear counterexample: even if all chosen Artin–Schreier character classes are independent and every individual parity is tiny, taking $d$ trace-basis residues at each of two poles lets a polynomial-size circuit reconstruct two field inverses and check their exact rational relation. Thus full geometric monodromy is not an adequate replacement for the distinct-zero restriction. The admissibility condition is substantive. This is not a counterexample to CFDA, which excludes that repeated-pole construction.

Nor is Theorem 1 an equivalence with unrestricted adaptive or full-domain quantum-oracle RKA-PRF security. The game specifies nonadaptive lists, a singleton message input, public field and gate-bounded postprocessing. One can implement coherent queries to the supplied list by counted lookup, but the observer is not given coherent access to all $q+1$ possible poles. The quantifiers matter.

## 3. The single-source, public-offset, and leakage boundary

For unit residues over arbitrary finite poles, a public-offset inverse-trace PRF on the same field with a uniform affine key and totalization at zero would imply the finite, unit-residue part of CFDA up to the bad-domain error. A fixed sequence sampler or an arbitrary-offset secure sampler whose modulus is secret does not imply the full all-configuration statement. Allowing arbitrary nonzero residues is naturally a related-key operation: each residue corresponds to its own scale of the key transformation; these are not generally one fixed global change of coordinates.

Here is a precise linear-leakage equivalence. Let $A_f$ be a list of $k$ distinct finite poles with marks $c_i/(x-a_i)$, and consider its totalized law on a uniform affine key $x\in K$. A marked leakage game additionally supplies an arbitrary public nonzero linear bit $\operatorname{Tr}(ux)$, using independent uniform output bits as reference while preserving the marginal law of the fair leakage bit. Its real law, conditioned on avoiding $A_f$, is exactly the source with the extra infinity mark $ux$. Conversely every projective configuration contains at most one infinity pole, so is either a finite-pole source (plus the infinity atom) or such an augmented source. Additive constants cause only free flips.

The totalization/conditioning errors are $\le k/q$ on affine inputs, plus $\le1/(q+1-k)$ when including the infinity atom. If the leakage game instead preserves the marginal after conditioning, that marginal differs from fair uniform by at most $k/q$, since the original linear bit was fair. Thus CFDA is equivalent, up to these explicit negligible domain/reference corrections, to **one** jointly secure family of arbitrary finite selected marks together with at most one arbitrary nonzero linear seed bit. It is not equivalent to a fixed-generator linear-leakage hypothesis for just the one binary-expansion configuration.

An ordinary PRG can be secure without any such leakage resilience: from a secure sampler $G(x)$ form $(b,G(x))$ with independent uniform seed bit $b$; this remains ordinary pseudorandom by conditioning on the first bit but fails the leakage test for $b$ by advantage $1/2$. This is a genuine source-model separation, not a proof of independence of the actual inverse-trace assumptions. Conversely a one-bit *unrestricted* leakage class containing the first output bit makes comparison to independent uniform impossible; claims about leakage resilience always require a specified leakage class and ideal. No claim is made for arbitrary many seed bits or adaptive functions of the secret.

## 4. A geometric information-loss theorem: identical source distributions, different Frobenius towers

A cryptographic observation law at one field, even the **entire exact output distribution**, does not identify the higher Frobenius character data. Here is a nondegenerate example with all eight outputs of positive probability, same geometric pole set, same conductor and full monodromy.

Let $K=\mathbb F_{16}=\mathbb F_2[T]/(T^4+T+1)$, encode elements by binary coefficient vectors. Use the same three finite poles $A=(0,1,2)$ for both configurations, zero additive constants, and residues
$$
c=(1,1,12),\qquad c'=(3,9,12).
$$
The complete law on the 14 good projective points is identical for both, with word counts indexed by bit-vector integer $0,\ldots,7$:
$$
(2,2,1,1,1,2,3,2).
$$
Now extend the field along the embedding into $K'=\mathbb F_{256}=\mathbb F_2[Z]/(Z^8+Z^4+Z^3+Z^2+1)$ sending $T$ to the binary element $78$ (a root of $T^4+T+1$). The marks and poles are extended, not reselected. The exact counts on the two 254-point good domains are respectively
$$
(36,28,34,28,34,28,22,44),\quad
(46,22,24,34,22,36,34,36).
$$
These are obtained by enumerating the field elements, computing inverse and trace in a polynomial basis, and including infinity. The verifier independently checks the embedding and all counts.

In particular, for the character using **all three** sites, no deleted-pole boundary line is present. The base Walsh sum for both is $+2$, and the extension sums are $-26$ and $+46$. The primitive genus-two Artin–Schreier curves for the full marked sum therefore have first-cohomology power traces
$$
(T_1,T_2)=(-2,26),\quad(-2,-46).
$$
Using the degree-four reciprocal Weil polynomial, with eigenvalue products paired by $q=16$, and Newton's identity $e_2=(T_1^2-T_2)/2$, their zeta numerators are
$$
1+2t-11t^2+32t^3+256t^4,
\qquad
1+2t+25t^2+32t^3+256t^4 .
$$
Thus the full fixed-field source distribution and even the entire base-field signed current (all eight Walsh coefficients) agree, but a character's geometric cohomological Frobenius tower is different. This is an actual arithmetic example, not a generic source-model construction. It proves that the relative geometric apparatus retains information lost by one-field cryptographic observation statistics; it does not prove that a conjecture bounding those statistics across **all** fields must be stronger than a security hypothesis across those same fields.

A further elementary example of non-equivalence of observation data and geometry is the puncture-deletion operation: it preserves a certain coordinate-pushforward only if the underlying domain remains fixed; if the sampling domain is enlarged, the boundary measure changes. Full relative character data and the localization triangle specify that difference, while generic PRG security gives no expression for it. Round XXX's weighted residue-kernel classification and XXXI's off-subline geometry address the actual character family, not a postulated random function.

## 5. Wild/tame cryptographic interface boundary

For odd characteristic, the $p$-symbol trace map and a single nonconstant simple-pole mark have the same related-key representation after fixed additive output shifts in $\mathbb F_p$. The exact safe-game equivalence holds with the $p$-ary uniform reference. It is an algebraic identity for sources, not a proof of a high-complexity odd-characteristic conjecture.

For a Kummer character of exact order $r\mid q-1$, the common-infinity family of marks $x-a$ is literally the fixed-public-field translated multiplicative-symbol source $\chi(x-a)$, excluding zeros. Thus the usual public-modulus Legendre PRF is a direct analogue when $r=2$, with the bad-domain conditioning explicit. Multiplicative characters of general rational functions introduce extra zero/pole labels and collisions; the tame functor is broader than that translated game and its security is not an automatic theorem. Secret-prime Legendre PRG security under random offsets has different public-parameter quantifiers and does not supply the fixed-field inverse-trace law.

## 6. Honest originality adjudication

- **Implications already inside the strong marked-related-key hypothesis:** NP outside P/poly and BQP, quasipolynomial PIT/BPP, post-quantum OWF, the samplable average-case NP problem, random-access phase PRS with its known cryptographic mechanism, the specific marked multi-view and linear key-leakage bounds. Once the exact security hypothesis holds, these deductions follow by the classical distinguishing/reduction mechanisms in XXIX–XXX. Some require the efficient geometric random-access evaluation, not just an abstract oracle. They are true conditional consequences, but not independent conceptual bridges establishing an SSS+ claim. The actual theorem-level equivalence in §2 rules out presenting them as distinct from the very same strong marked cryptographic assumption.
- **Specific geometric contributions:** the canonical relative AS/Kummer character-cohomology functor, exact conductor and puncture corrections, residue kernel classification and global collapse bounds, off-subline structure, parity-vs-nonlinear countermodels and actual super-Weil absolute mass. These are concrete unconditional structural results, not merely interpretations of an abstract PRG. They would remain meaningful even if the core assumption were settled tomorrow. §4 gives a real information-loss separation. But none proves that an established stronger related-key assumption fails to imply CFDA; the exact matched comparator does imply it.
- **What “equivalent” means here:** equality with an explicitly defined marked, distinct-zero, nonadaptive cryptographic experiment; we have not found a published theorem proving security of that experiment, or a published conjecture with precisely all its parameters. We do not claim new logical independence or assert that the formulation was already published word-for-word. Conversely we cannot infer novelty from not finding it. No proof of P≠NP or a PQ primitive has been obtained.

The correct ceiling assessment must distinguish very deep conditional reach from genuine structural unification of two independent barriers. The core hypothesis is a strong security conjecture on a concrete source, not a proven new mathematical duality forcing independently linked Millennium problems. The cohomological and geometric analysis is valuable, but the unconditional theorems do not upgrade this exact security equivalence to a second AMCA-level architecture.

## Primary sources and precise literature boundary (27 December 2026)

1. [Chen, Gómez, Winterhof, Distribution of Digital Explicit Inversive Pseudorandom Numbers and Their Binary Threshold Sequence](https://personales.unican.es/gomezd/Articles/Zhixiong/InversiveDigital/Inversive.pdf) and [Mérai–Yayla (2015)](https://doi.org/10.1016/j.disc.2015.04.007): classical inverse-coordinate discrepancy, correlation and linear complexity. These are not arbitrary nonlinear quantum circuit-security theorems at the CFDA scales. The coordinate functions themselves are classical.
2. [Corrigan-Gibbs and Wu, The Pseudorandomness of Legendre Symbols under the Quadratic-Residuosity Assumption, TCC 2025](https://people.eecs.berkeley.edu/~henrycg/pubs/legendre-qr/) explicitly prove a secret-prime/random-public-offset conditional result and explicitly exclude the public-prime extension. [Legendre Sequences are Pseudorandom](https://eprint.iacr.org/2024/1252) concerns related conditional Legendre security. [Gold OPRF: Post-quantum oblivious power-residue PRF, 2025](https://www.amazon.science/publications/gold-oprf-post-quantum-oblivious-power-residue-prf) studies a public-prime power-residue primitive and separate plausible assumptions; none proves the fixed public binary marked inverse-trace experiment.
3. [Bellare–Cash, Pseudorandom Functions and Permutations Provably Secure against Related-Key Attacks, Crypto 2010](https://www.iacr.org/archive/crypto2010/62230663/62230663.pdf) gives the established RKA framework and group relations. [Related-Key Security for Pseudorandom Functions Beyond the Linear Barrier](https://opencryptology.org/2014/488) deals with more involved relation classes, including fixed algebraic assumptions. [Related-Key Secure Pseudorandom Functions: The Case of Additive Attacks](https://eprint.iacr.org/2014/478) studies relaxations for additive relations. These references concern security models or constructions of other primitives, not an existing proof for this concrete Möbius inverse-trace source.
4. [Dodis, Pietrzak et al., leakage-resilient pseudorandom functions/permutations](https://cs.nyu.edu/~dodis/ps/lr-prp.pdf), [Leakage-Resilient Symmetric Cryptography](https://eprint.iacr.org/2013/370) and [Privacy with Leakage from Falsifiable Assumptions, ePrint 2026/2551](https://eprint.iacr.org/2026/2551): leakage assumptions must specify the allowed leakage function, ideal distribution and invocation structure. The one-bit nonadaptive linear leakage interface in §3 is specific and substantially narrower than unrestricted continuous leakage. The recent work is not used as a proof input.
5. [Ji–Liu–Song, Pseudorandom Quantum States](https://eprint.iacr.org/2018/544), [On the Limits of Stretching Quantum Pseudorandomness, 2606.24736](https://arxiv.org/abs/2606.24736), and [Function-like pseudorandom unitaries generate pseudorandom quantum processes, 2610.01038](https://arxiv.org/abs/2610.01038): PRS, coherent-label and adaptive quantum interfaces have their own distinct models. CFDA's finite-word observations do not automatically provide these stronger coherent oracles. No recent theorem bears any conditional reduction.
6. [Key recovery attacks on the Legendre PRF, ePrint 2019/862](https://eprint.iacr.org/2019/862) and [Legendre PRF (Multiple) Key Attacks, 2021/645](https://eprint.iacr.org/2021/645) establish/consider attacks in other symbol/field regimes. Their precise hypotheses and costs cannot silently be transferred to one trace bit per distinct simple pole in characteristic two.

This is a focused primary-source comparison, not an exhaustive priority proof. All new equivalences above are direct algebra/conditioning reductions, not applications of unverified current cryptographic conjectures.
