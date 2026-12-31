Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XC | A two-cut can change the cap without blocking the reduction

**Outcome B: advance to Phase 3 for falsification.** The [frozen law](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseOne.lean) is unchanged and unresolved. We found no bridgeless counterexample. The most useful negative finding is that treating two interfaces of a single outside graph independently adds thousands of false boundary choices.

[Lean proofs](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseTwo.lean) · [tests and code](six-gate-audit.md) · [comparators](firewall.md) · [verification](verification.txt)

## Reduction theorem

An edge is flexible if it is in some cut of size at most three. Its allowed nonzero integer magnitudes are 1 through 4. All other edges are protected and get only 1 or 2. Reference directions do not constrain signs. Connectivity bounds ignore empty cuts.

**It suffices to test graphs whose every nonempty cut has size at least three** (`reduction_to_three_cuts`). To see why, take a two-cut {e,d} and contract e to its target. The vertex type shrinks; the index e stays as a loop so no other edge needs renumbering. Loops can be discarded independently.

* Cuts downstairs pull back exactly. Switching a shore by symmetric difference with the given two-cut removes e from any cut using it, toggles d and preserves every other membership. Size cannot increase. Thus bridgelessness is equivalent, and only d among surviving edges can change protection.
* A circulation downstairs lifts by correcting e to cancel imbalance at its old source. All vertices other than the two endpoints are already balanced, and total divergence is zero. Summing Kirchhoff over the shore gives |f(e)| = |f(d)|. This forces a legal nonzero value, since both edges were flexible. Hence every localized solution downstairs suffices upstairs.
* For a bidirectional characterization, keep the old cap on d and ignore the redundant loop's tighter bound (`two_cut_exact`). For the ordinary contracted graph, a **specified** solution need not descend. Subdivide one of five parallel edges. Give the two serial legs magnitude four and the other four edges unit magnitude with balancing signs. After contraction the mate is protected. No localized contracted solution keeps its value, even though another one exists (`mate_flip_obstruction`). This is not failure of existence equivalence.

## What a minimal obstruction would have to avoid

The block identities hold for injective vertex embeddings with at most one common vertex, including disjoint union and a one-vertex wedge. Restricting a cut to both sides adds the sizes; extending a shore constantly across the other piece realizes either side alone. Conservation away from the articulation forces conservation there by total divergence. Thus localized assignments factor exactly, as does bridgelessness. Two nonempty edge parts in a bad such gluing give a strictly smaller bad part (`block_bad_strict_piece`).

Loop insertion/deletion is neutral. Subdivision preserves all **other** small-cut classifications and makes both serial edges flexible. It preserves localized existence exactly on a previously flexible edge. In general the exact equivalent condition removes only that edge's protected cap, not its nowhere-zero requirement. The four-parallel example shows the qualification is needed for assignment-level descent.

Even degree everywhere is equivalent to an integer NZ2, by the constant-one mod-two assignment and Phase 1 lifting. Even **two odd vertices** suffice for NZ3 on a bridgeless graph (`two_odd_localized`). Demand +3 and −3 there. A separating cut has odd cardinality and cannot have size one. The cut test and parity convert these demands into a signed unit orientation by integral box feasibility. Reduce modulo three and lift. Thus a smallest obstruction, minimizing vertices then edges and discarding isolates, must have at least four odd vertices, no one- or two-cut, no loop and no articulation splitting edge blocks. These last minimality consequences use the usual decomposition into components and blocks; the kernel statements give the reductions, not a classification of all graphs.

## All three coordinates matter

The auxiliary family uses (small-cut threshold, flexible cap, protected cap). At (3,4,2) it is exactly the Phase 1 law. The kernel refutes every strict coordinatewise tightening within that box (`threshold_strict_lower_refuted`).

| Test | Witness | Why the tightening fails |
|---|---|---|
| (2,4,2) | K4 | Every nonempty cut has size at least three; no NZ3. |
| (3,3,2) | Petersen | All edges lie in 3-cuts; no NZ4. |
| (3,4,1) | Five parallel edges | Protected throughout; five signed units cannot sum to zero. |

The Petersen check reduces to 729 free nonzero mod-four tuples, with the remaining values forced by conservation. All three graphs also have explicit positive witnesses for the original law. This establishes necessity, not sufficiency.

## What the attacks found

**Boundary correlations.** `signed_interface_iff` proves that one may split any assembled edge set and test exact opposite divergence vectors, with capacities computed on the whole graph. Across 19 six-port layouts and every wiring, the smallest numbers of common signed tuples were:

| Minimum nonempty cut | Wirings | Minimum overlap |
|---:|---:|---:|
| 1 | 288 | 0 |
| 2 | 3,312 | 272 |
| 3 | 10,080 | 782 |

All 13,392 admissible wirings passed. The excluded failures matter: for instance, two ports of one core can meet the same outside degree-three vertex, leaving a bridge to the rest. The replay checks the entire distribution, not only this pattern. In the 3-cut stratum the tightest case uses two ring cores and one Petersen graph with two nonadjacent vertices deleted.

**Protected edges without protected blocks.** All 131 hybrids have witnesses. Among their 1,796 protected occurrences, 656 belong to no 4-edge-connected subgraph. This happens in 100 records. Peeling the protected graph identifies those edges but does not authorize relaxing their caps.

**Residue and height traps.** With representatives r in {0,1,2} write f=r−3t. On a protected edge, zero residue is impossible and the carry is 0 or 1. For a flexible nonzero residue it lies between r−2 and r; for zero residue it is ±1. Require div r = 3 div t. This is exact (`mod_three_interface`). A mixed four-vertex example has a locally admissible conserved residue whose zeros form just a three-edge star; every lift forces three values ±3 at its center, impossible. Another residue works. Acyclic zeros are not enough.

On a strip of m+1 vertex pairs, consecutive pairs span K4. Pin both members of pair i to i modulo three. They must differ by three. Adjacent minima differ by at most one, hence exactly +1 by the pins. The required span is m+3 and is attained; unpinned, span three works for every length (`strip_span`, `strip_attained`, `strip_unpinned`). In Python, all 343 mixed odd-wheel networks and 12 decorated drift chains have unrestricted witnesses. A bounded-window search alone could have falsely rejected the pinned cases.

## Phase 3: force correlated choices at genuine three-cuts

The two-cut theorem removes the lowest-overlap admissible cases from the minimal search. Start with the 782-tuple two-core pattern, not independent two-port insertions. Assemble several *overlapping* three-terminal constraints around a cyclic network. Recompute cuts and reject bridges; reduce two-cuts. Retain the entire signed joint relation for each shared block and test the full join, not just pairwise intersections. Concentrate on sparse relations where each marginal is feasible but a global sign or magnitude pattern is forced. A failed fixed pinning or one incompatible orientation is not a refutation. Only empty full feasibility on a bridgeless input would qualify.
