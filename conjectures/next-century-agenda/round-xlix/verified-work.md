# Verified Levin work: an amortized proof-information transport law

## 1. Typed verification and resource measures

A Cook–Reckhow proof system can be presented as a polynomial-time decidable relation R(τ,w) with τ a tautology precisely when at least one w is accepted. A proof string is explicit. For a general uniform decidable relation R(x,i,w), let the common public context x specify a finite ordered list of m≥1 requests (i=1,…,m), each with at least one accepted certificate. Context and index are available to the decoder. Fix once and for all a deterministic universal binary program machine U with standard multitape simulation overhead polynomial in program length and logarithm of elapsed time (a simulation of t steps takes t·poly(|p|+log(t+2)) steps). Time includes input-size charge |x|+log(m+1), output and verification by R. For a program p producing an accepted certificate in charged time t put
$$
L(p,t)=|p|+\lceil\log_2(t+2)\rceil.
$$
Let k_i(x) be its minimum for the i-th request, and K(x) the minimum for a program outputting the whole explicit ordered certificate tuple, with joint verifier performing all component checks. Programs are finite and may include arbitrary constant data. Tuple encodings are length-delimited with linear/polylogarithmic overhead. The convention t≥input size rules out hidden input-reading costs; it is not an assertion that all ordinary K^t definitions use this convention.

This is a verified, relation-valued Levin measure, directly related to the information-efficiency function i_P introduced by [Krajíček 2104.04711v2, §§2–4](https://arxiv.org/html/2104.04711v2). It is distinct from fixed-time plain K^t, probabilistic pK^t, or quantum resource measures. No cryptographic experiment is assumed.

## 2. Uniform exact budget search

For integer b≥0 enumerate all programs of length l≤b, allowing each at most 2^{b-l} computation-plus-validation steps. Test its verified output, stopping at the first valid one. If one has L(p,t)≤b, the search succeeds: its allowed time is at least t+2. For each length l there are at most 2^l candidates, so the total scheduled work is ≤(b+1)2^b; simulation overhead is poly(b+1), because |p|≤b and log allowed time≤b. Enumeration, clocking, memory initialization/reset and checking are included with polynomial-in-b overhead per scheduled step. Reading large input is charged for each candidate (if the charge already exceeds its time slot, skip it); this is uniform even as x varies. Thus the search cost is at most C_R (b+1)^C_R 2^b.

Sequential search at budgets 0,1,… until verified success has work bounded by C'_R (k_i+1)^C'_R 2^{k_i}, since Σ_{b≤k}2^b<2^{k+1}. This is genuine proof search (not just guessing the shortest description). If no certificate exists, it never reports one. Verifiers, output and time bounds are explicit; no undecidable search oracle is used.

## 3. Batch information is nonadditive (uniform all-relation theorem)

Write k_* = max_i k_i. Then
$$
k_* - O_R(\log(K+2))\ \le K\ \le
\log_2\left(\sum_{i=1}^m 2^{k_i}\right)+O_R(\log(k_*+2)).
\tag{1}
$$
Proof of the upper bound: a single fixed program (O_R(1) bits) reads m from the context, runs the verified budget search of §2 for each request and concatenates outputs. Its time, including final verification, is ≤ C_R (k_*+1)^C_R Σ_i2^{k_i}, since verification costs of the successful runs were charged. Take the binary logarithm and add the constant program length. For the lower bound take an optimal batch p,t and a fixed extraction wrapper: with input (x,i), run p, check the tuple or extract and verify its ith coordinate. Its charged time ≤ t·poly(|p|+log(t+2)), description length |p|+O_R(log(|p|+2)) with standard self-delimiting embedding. Taking logs yields k_i≤K+O_R(log(K+2)) uniformly. ∎

In particular K≤k_*+log₂m+O_R(log(k_*+2)). This gives an all-order maximum/log-sum-exp law, not additive symmetry of information. Even fully independent proof obligations can be searched sequentially by a single program without paying the sum of their minimum Levin descriptions. Conversely the lower estimate is a projection, not a sum: shared computation may be amortized. In this logarithmic-work normalization, no unrestricted universal law of the form K≥c Σ_i k_i−o(Σ_i k_i) with absolute c>0 is possible.

**Actual Frege calibration.** Use m distinct axiom instances A_i→(B→A_i), B a fixed literal, each A_i a syntactically distinct formula of length Θ(n), e.g. an indexed conjunction of n literals; let m≤n and n≥2. Choose a usual Frege system containing that axiom schema (or its constant-pattern derivation); Extended Frege admits these proofs. The common context has explicit length O(mn log n), with a fixed finite alphabet encoding chosen so each formula has length at least n. A uniform program prints each instance and its one-line proof, checking in time polynomial in the context length. Every successful decoder must output a proof containing the conclusion and pay at least the context size. Hence k_i=Θ(log n) and K=Θ(log n) uniformly for m≤n, while Σ_i k_i=Θ(m log n). Taking m=n disproves the additive law already for actual unrestricted EF, not by assuming a hard family of tautologies. This does not claim a superpolynomial lower bound for EF or separate P from NP.

The theorem is a precise batched consequence/refinement of the classical universal proof-search mechanism; it is not advertised as a replacement for Krajíček or a new hardness conjecture.

## 4. Proof-count inflation under feasible equivalence

There is another obstruction to taking an unweighted proof census as a canonical information current. Given any polynomial-time verifier P(τ,w), define P_b on proof encodings with two modes:
- mode 0: 0||w, accepting exactly when P(τ,w);
- mode 1: 1||enc(w)||z, with a fixed uniquely decodable length prefix, where P accepts and z ranges over all binary strings of length b(|τ|).

Here b≥0 is any nonnegative polynomial-time computable polynomially bounded integer function. Both systems prove the same tautologies. The forward proof translation adds the zero bit; backward translation strips the mode and padding in polynomial time, so they p-simulate each other. The shortest proof in P_b has length s_P(τ)+1 (mode 1 is no shorter). But each original proof has exactly 2^{b(|τ|)} mode-one variants, all identical in projected proof meaning. At a specified original length L the raw count of marked variants is 2^{b(|τ|)} times the original count. For b(n)=n^a, a arbitrary fixed, the entropy of this marked fiber jumps by exactly n^a bits without changing minimum proof lengths beyond one bit. In verified Levin weight the forward and backward translations give multiplicative constant bounds and logarithmic additive input overhead (polynomial parsing), and mode 0 even gives a near-direct upper bound. Thus raw proof number/entropy, unless quotiented or explicitly weighted by a resource model, is not invariant under standard proof simulation. This is an actual polynomially equivalent Cook–Reckhow construction; it proves no hardness of native EF.

## 5. Reductions and their limitations

If a proof system has no polynomial length bound, that system is not polynomially bounded; **a lower bound for one system alone does not prove NP≠coNP**. The exact Cook–Reckhow equivalence:
- If NP=coNP, TAUT has a polynomially checkable witness relation of polynomial witness length; this is a polynomially bounded proof system.
- If a polynomially bounded proof system exists, guess its short proof and verify; TAUT∈NP, hence coNP⊆NP and NP=coNP.

Non-automatizability or large k_i with short proofs concerns search, not directly size; universal search and (1) articulate this difference exactly. The implication from a difficult fixed-time complexity problem to OWFs in specified average-case regimes is already in Liu–Pass (see firewall), with a specific uniform hardness and time regime, not from arbitrary high-description strings. No independently derived two-open-pillar central law has survived, and (1) rules out a naive additive information-conservation candidate. High proof-search information plus a separate circuit lower bound is a conjunction, not an architecture.
