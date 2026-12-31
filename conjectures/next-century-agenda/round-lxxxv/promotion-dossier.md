<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Specification #5 · Three complementary currents

**Round LXXXV · 31 December 2026 UTC · Original, Open*, 3-Phase Crucible Verified.**
This is referee-authorized benchmark registration, not a proof of the conjecture or a new Master seat. [Statement](../../../lean4_challenge/NextRiemannChallenge/ThreeComplementCurrent.lean) · [Kernel bridges](../../../lean4_challenge/NextRiemannChallenge/ThreeComplementCurrentSanity.lean) · [Comparator notes](firewall.md).

### What one witness must do

For each finite bridgeless loopless cubic multigraph, choose six indexed perfect matchings, covering **each edge occurrence exactly twice**. In the same six slots choose circulations over ℤ/5, each zero on its matching. At most three whole circulations may be nonzero. Their sum must be nonzero on every edge. A circulation can vanish on parts of its complement. Matchings need not be distinct. No slot set, cover or orientation is fixed across graphs.

This immediately supplies the cover and the 5-flow; independently chosen witnesses for the two classical problems need not meet this support condition. Neither a general converse nor logical independence has been established. In particular, an impossible **fixed** cover does not refute existence on its graph.

### Semantic audit

The 79-line file has four targeted Mathlib imports and no project dependency. The two carrier conversions copy source, target, loop exclusion and degree data without reindexing; both composites reduce to the identity. Incidence is a transparent abbreviation. Bridgelessness means endpoint reachability after deleting that occurrence, not all parallel copies. The matching, current, and graph predicates transfer definitionally. Universal laws transfer in both directions by instantiation on the copied graph, at the same universes and for every budget.

| Frozen evidence | Kernel results | Separate computational evidence |
|---|---|---|
| [I](../round-lxxxii/README.md) | Two active rows iff Class One; Petersen needs and admits three; both projections. | 15 graphs, including two 52-vertex Petersen-coloring obstructions. |
| [II](../round-lxxxiii/README.md) | All odd Flower graphs from J5 have threshold three. A J7 cover needs four. | 23,772 covers across 14 graphs, 475,440 triples; 450 failing covers. |
| [III](../round-lxxxiv/README.md) | Every crossed W-chain of order 52+8k is bridgeless, not Petersen-colorable and has threshold three. Both fixed-cover orientation implications fail. | 101 positive instances including 31 minimum oddness-four graphs and two index-five graphs. |

A bipartite Tait-colored opposite cap permits exact same-budget two- and three-cut reductions. The ten normalized single-port codes do not assert joint compatibility at several ports. No search row in the table constitutes a universal proof.

### Intrinsic results added at promotion

* An unoriented isomorphism transports vertices and edge occurrences separately. A reversed edge negates its current, cancelling its incidence sign change. Deleted-edge paths can be reversed; matching counts and whole-row support are unchanged.
* A common permutation reindexes the six pairs without changing the total. Independent units preserve layer support and activity; **one common unit** preserves the nowhere-zero condition on the total.
* For a disjoint sum the same budget works exactly when it works on both summands. Normalize each support into the first min(k,6) slots before gluing. The cost is a maximum, not a sum.
* On arbitrary finite graphs, choose normalized witnesses by connected component, not separately at each vertex. Each incident star sees one consistent choice. This reduces the universal problem to connected graphs without changing k. The empty graph admits zero rows; conversely, a zero budget forces no vertices.

The next referee decision concerns the standalone benchmark and its exact transport, not the truth of the open law.
