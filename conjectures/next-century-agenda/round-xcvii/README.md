Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCVII · Campaign XXXIII Phase 1 · Outcome A

**PrefixTriBalancedCSS is false.** Even if we impose the CSS budget only at the end, imposing both local inequalities at every step can make that budget impossible. This is not a counterexample to either classical conjecture. No new specification.

## The 53-vertex proof

Take the complete cyclic blowup A → B → C → D → A, with respective sizes
41, 3, 5, 4, no diagonals, A, B and D transitive tournaments and C independent.
The four-block quotient has no digon or triangle, nor can a directed triangle use just two blocks. The graph is strongly connected. There are
41·5 + 3·4 + binom(5,2) = **227** missing unordered pairs.

For any ordering satisfying both step inequalities, consider its **last vertex outside A**.

* It cannot be in B: all five C vertices precede it, but it has only four nonneighbors.
* It cannot be in C: all four D vertices precede it, but it has only three in-neighbors.
* Thus it lies in D. It has only three nonneighbors, so at most three A vertices can precede it.

At least 38 A vertices follow. Each sends three arcs back into B. Thus **2B ≥ 2·38·3 = 228 > 227**. This argument quantifies over every ordering, not just block permutations.

[Lean source](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIIIPhaseOne.lean):
the rank equivalence is the inverse of the listing permutation. Its codomain size must equal the vertex count. Missing pairs are counted at the later endpoint; `missing_invariant` proves independence of the rank by double counting. The proof uses finite checks for sizes, degrees and positive profiles, not for enumerating orders. `last_outside`, `forced_tail`, `balanced_cost` and `trap_missing` imply `balance_excludes_total`, `trap_no_order` and **`prefixTriBalancedCSS_refuted`**.

## Diagnosis (kernel)

In internal transitive order, list D, the first 40 of A, B, C, then the last of A.
Only C (four backward arcs each) and the final A (three) contribute.
At each C step there are already at least 40 missing pairs, enough even for the entire C contribution. At the last vertex (b,f,nd) = (3,44,5), with 23 backward arcs overall. Both **GlobalTriBalancedCSS and PrefixCHCCSS** hold via this same order. TriBalancedVertex holds at that last vertex. B,C,D,A separately witnesses every-step balance. See `exact_diagnosis`, `trap_chc` and `trap_css`. None of the weaker laws is settled universally here. The general conditional projections are also checked, without invoking the refutation.

## Stronger count and smaller examples (ordinary proof and replay, not Lean)

Use sizes (a,b,c,d) with a ≥ b, c > d > b > 0. One may also put a directed cycle on C when c ≥ 4: internal in/out degrees there are equal, so C is still excluded as last outsider. Let k ≤ b be the number of A vertices before the last outsider. The remaining a−k force (a−k)b backward arcs. For each of the k early vertices Aᵢ and each Bⱼ, pack the directed cycle
Aᵢ → Bⱼ → Cᵢ → Dⱼ → Aᵢ. These kb cycles are arc-disjoint from each other and from those forced arcs. An internal C cycle adds another disjoint cycle. Thus the exact balanced minimum is ab + ε (ε = 1 for the cycle, 0 otherwise), attained by B,C,D,A in natural order. The missing count is ac + bd + binom(c,2) − εc.

* The 53-vertex balanced minimum is 123; unrestricted minimum 15 by the replay DP.
* (18,4,6,5), independent C: 2·72 > 143. (16,3,5,4), cyclic C: **28 vertices**, 2·49 > 97. No minimality claim.
* Taking b ≥ 3, d = b+1, c = b+2 and a = b³ with independent C makes balanced minimum / missing count tend to 1. Ordinary orders D,A,B,C cost just cd. The gap is not a rounding accident.

## Reproduction

Run `python3 replay.py` (stdlib 3.11+, assertions on). Exhaustive augmentation adds one vertex with all three relations per old vertex, pruning exactly directed triangles; degree-pair sorting with **all** within-tie permutations is a complete canonical key. All 1, 2, 6, 32, 317, 6,583 types through order six pass both screens. Subset DP minimizes backward count over valid prefixes; retaining only a minimum is exact since later costs depend only on the set. A second DP uses four block sizes for 27,648 blowups (237 failures). A last transitive maximum dominates other choices in that block and leaves an isomorphic remainder. Direct cycle certificates supplement the DP. No external solver, floating point, random seed, or kernel reliance on replay. Outcome A stops the pass-only SAT and annealing program.
