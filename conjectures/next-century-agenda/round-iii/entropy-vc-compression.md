# Original — Bounded-VC Entropy Compression Conjecture

**Origin: Original (proposed criterion), 26 December 2026 UTC. Screening: S* candidate, not SSS.** This is a new positive-law boundary for the Round II [Robust Entropy Undecidability Conjecture](../sss-frontier/robust-entropy-undecidability.md) (REUC). It is not the claim that unrestricted entropy inequalities are decidable.

## Statement

For finite jointly distributed X=(X_1,…,X_n) with H(X)>0 write h_X(S)=H(X_S)/H(X). For a finite family F of subsets of [n], its VC dimension is the maximum size of A⊂[n] on which the traces {S∩A:S∈F} contain every subset of A. Let w_S≥0 with ∑_{S∈F} w_S=1.

**Conjecture (weighted finite-world approximation):** for every integer d≥0 and ε>0 there exists an integer M=M(d,ε) such that, for every n, F of VC dimension at most d, every choice of w, and every X as above, there exist Y_1,…,Y_n with positive joint entropy and joint support size ≤M satisfying

$$
\sum_{S\in F}w_S|h_X(S)-h_Y(S)|\le\varepsilon.
$$

The bound is on the number of possible **joint** outcomes, not the alphabet per variable. The requested bound is non-effective at first; demanding a computable M(d,ε) is a strictly stronger version. The weighted discrepancy is essential, not an aesthetic relaxation.

If true, for every fixed d and fixed tolerance, normalized linear entropy optimization over *arbitrarily many variables and terms* of bounded VC dimension is approximable by a finite-world search. Any constant-gap halting reduction for REUC would need coefficient support families with unbounded VC dimension. This would connect the limits of information inequalities and projection-counting (via the REUC reductions) to the combinatorial complexity of set systems, independently of the size of the world generating the entropy. In particular, supports of bounded arity, even with arbitrarily many terms, have bounded VC dimension; merely increasing their number would be insufficient. This is not a claim of polynomial-time decidability.

## Unconditional theorem: bounded poset width already suffices, even in uniform distance

For a family F of width at most w under inclusion (equivalently by Dilworth a union of w chains), and every fixed ε>0, there exists M'(w,ε), independent of n and |F|, such that **every** h_X is within ε on every S∈F of some normalized entropy profile of joint support ≤M'. More generally this theorem holds when a union of w chains carries all but a small fraction of the weights, after adding that fraction to the approximation error.

**Proof.** Fix η<ε/3. On each chain, split the terms by bins floor(h_X(S)/η); there are at most floor(1/η)+1. Retain the first and last member of each nonempty bin, along with [n] if necessary. The total number of retained terms is ≤2w(floor(1/η)+1)+1. Partition [n] into nonempty membership-pattern classes for the retained terms. There are at most q=2^{2w(floor(1/η)+1)+1} such classes. Replace X by q or fewer tuple variables, one for each class. Their joint entropy is exactly H(X) and their normalized entropies agree on the retained terms, which are unions of whole classes.

For each r≤q, the closure of the normalized entropy profiles on r variables is a compact subset of [0,1]^{2^r}. It has a finite η-net whose centers are actual profiles of finite rational laws of positive joint entropy: finite laws are dense by definition of the closure, and at each such law rational probability approximation preserves normalized entropies in the limit. Let M' be the maximum of their finite joint support sizes. This is a nonuniform existence argument, not an algorithm for finding all the nets.

Choose a net center within η of the compressed law. Give each original variable the net-center variable assigned to its membership class. At each retained set the resulting h_Y differs from h_X by at most η. Each omitted term S has retained lower and upper bounds L⊂S⊂U in the same bin. Monotonicity of h_Y gives h_Y(L)≤h_Y(S)≤h_Y(U); h_X(U)−h_X(L)<η (or zero for equal values). Thus |h_Y(S)−h_X(S)|≤2η<ε. The restored joint support is no larger than M'. QED.

This is stronger than the Round II fixed-sparsity barrier: w=1 can have n distinct nonzero entropy coefficients and n distinct membership roles. No bound on the original number of variables or on chain length is needed.

**Algorithmic consequence, honest scope.** Fix w and a rational normalized promise gap δ>0. Hardcode the finitely many nets for η<δ/8 (existence suffices for a fixed promise). Enumerate every subset of ≤2w(floor(1/η)+1)+1 retained terms, compress by its membership classes, and for each appropriate net law lift the variables back. The resulting finite list of rational laws approximates the minimum linear objective of ℓ1-normalized coefficients within 2η, because the proof supplies an appropriate choice and the lift is always a genuine finite law. Certified numerical entropy evaluations to error η are computable for each candidate. This decides the gap promise, with no assertion of a uniform procedure to produce the hardcoded net as w or δ varies. The argument also works restricting all finite laws to binary linear laws, by taking a finite net of their normalized rank profiles and closing under tuples and copies. The original hard entropy gap cannot emerge from support of bounded width.

## Counterexample: VC dimension cannot replace width for the uniform-distance theorem

Let F consist of all singletons and all pairs on n≥3 variables; its VC dimension is exactly 2 (for n≥3). Choose q=2^t≥n, let independent uniform U,V lie in F_q, and for distinct slopes a_i set X_i=U+a_i V. Every singleton has normalized entropy 1/2 and every pair has normalized entropy 1. The variables are binary linear over a two-dimensional F_q seed.

For any fixed joint support size M, variables Y_i induce partitions of their joint sample space into at most Bell(M) distinct types. If n>Bell(M), there are distinct i,j with identical partitions, hence h_Y({i,j})=h_Y({i})=h_Y({j}). Uniform error <1/4 is impossible: the correct singleton and pair values differ by 1/2. This is a genuine obstruction even for VC dimension 2.

This counterexample does **not** disprove weighted approximation. For the same MDS profile, assign each variable independently one of L distinct slopes in a new field of size at least L, using an independent uniform pair as seed. If at least two slope labels occur, singleton errors vanish and distinct-label pair errors vanish, with collision probability 1/L giving pair error 1/2. For a guarantee that the joint entropy stays the full seed entropy without a probabilistic exceptional event, one may instead force distinct labels for two fixed variables; choose these so their total incident nontrivial weight is small for n large, or simply condition on the event at least two labels occur. Its probability is 1−L^{1−n} and tends to one; for n≤L choose distinct labels deterministically. Thus weighted mean error can be made arbitrarily small with bounded L, and the example forces the proposed distinction between uniform and weighted approximation.

## Why the question has not been reduced to the usual VC sampling theorem

Sampling finitely many weighted terms gives few membership patterns on that sample. Compressing to those patterns is exact on sampled terms, but does not control entropy on unobserved terms: variables can have arbitrary dependence within a pattern class. VC sampling controls empirical set-membership frequencies, not the nonlinear entropy of a tuple. The bounded-width proof succeeds because retained endpoints bound every term by inclusion. For bounded VC dimension there need not be any such brackets; all pairs are already an antichain. A valid proof must bridge this gap rather than invoke uniform convergence for the wrong function class.

The strongest falsification target is a family of bounded-arity terms and weighted objectives whose near-optimal entropy profiles require unbounded joint supports at one fixed tolerance. On the positive route, start with arity two: can weighted singleton/pair entropy patterns from arbitrarily complicated dependent variables be approximated by a finite-world law? A proof of a general bounded-VC law would then sharply constrain possible information-theoretic undecidability mechanisms.

## Prior art and grade

- [Chen, Dec 15 2026](https://arxiv.org/abs/2612.24918) reports exact undecidability even with fixed variable count, with finite binary linear witnesses; this does not imply fixed normalized gap hardness. The conjecture here concerns positive error, arbitrary n, bounded set-system complexity.
- [Chen–Yeung, partition-symmetrical entropy functions](https://arxiv.org/abs/1407.7405) classifies when partition-symmetric almost-entropic cones are described by Shannon inequalities. That is a different symmetry condition, not VC-bounded weighted compression. We do not claim their polyhedrality result or usual VC bounds as original.
- The closest prior results on entropy cone approximability and finite witness bounds require a deeper review. No general theorem or disproof of the stated weighted VC law was located in the focused search.

S* is a provisional conceptual research grade: the full statement would identify a universal information-law complexity barrier, with a precise proved case and a sharp obstruction to a tempting strengthening. It is not a proved S-level result and is not nominated as SSS merely from its connection with REUC.
