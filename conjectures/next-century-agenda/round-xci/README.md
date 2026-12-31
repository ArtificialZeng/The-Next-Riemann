Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCI | What survives a three-cut?

**Outcome B.** The unchanged [CutLocalizedFiveFlow](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseOne.lean) survived the final campaign tests. Recommend independent review for a separate Round XCII standalone specification. No registration or tier change here. The universal assertion remains open.

[Kernel module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseThree.lean) · [replay and six gates](six-gate-audit.md) · [source limits](firewall.md) · [verification](verification.txt)

One integer Kirchhoff circulation must have magnitudes 1 through 4 on edges belonging to a cut of size at most three, and 1 through 2 on every other edge. The latter edges are **protected**. As before, nonempty cuts are counted with multiplicity, and empty cuts between components impose no condition.

## What Lean establishes

**Three-cuts.** By [Phase 2](../round-xc/README.md), it suffices to test graphs with no nonempty cut smaller than three. Fix such a graph and a three-cut. Collapse the opposite shore to one vertex in each of two copies. Retain lost indices as loops and unused labels as isolates. Then:

1. Every retained edge, including each port, has exactly its old cap. A cut downstairs pulls back. For an internal edge with a small-cut witness S, intersect S with the retained shore T. Submodularity keeps the intersection small if the union has nonempty boundary. Otherwise T minus S has the same boundary as S. See `internal_uncross` and `cap_small_iff`.
2. A global solution exists **iff the two capped shores have solutions agreeing on the three signed edge values** (`three_cut_shore_iff`). This uses the inherited reference orientation; outward signs alone would be opposite. Projection can reset discarded loops to 1. Gluing is valid without assuming a minimum cut. There is no assertion that arbitrary independently chosen solutions agree.
3. Literal crossing minimum three-cuts cannot have all four corners with nonempty boundary (`three_cuts_uncrossed`). Each side of the first cut would contain at least two internal edges of the second. Cycles of three-wire interfaces are therefore distinguished from branching networks with actual three-edge cuts.

**Calibration against triangle expansion.** A three-cut has 36 possible ordered outward triples before graph-specific restrictions, 18 with first entry positive. A capped triangle realizes every one. For boundary currents x,y,z with x+y+z=0, choose internal currents t,x−t,y+t in the K4 orientation. The allowed t lie in the common radius-four interval about 0,x,−y with those three distinct centers removed. The exact count is **6−max(|x|,|y|,|z|)**, always 2–4. See `three_port_balance`, `alphabet91_size`, `portRow91_iff`, `triangleChoices_card` and `triangle_universal`. This local calculation does not assume the existence of any flow on the opposite shore.

**Gauge.** A vertex bijection and an edge-occurrence bijection, with an independent reversal flag at each edge, transport signed currents by negating the reversed entries. The maps compose and have inverses. Cut cardinalities, edge classes, divergence, ordinary and localized feasibility transport exactly. `flipEdges` includes arbitrary masks on the same carrier. No loss of a distinction between parallel occurrences is allowed.

**Bundles.** With m parallel occurrences between distinct a,b, remove all m. A bundle edge is flexible exactly when some residual a–b cut has size at most 3−m, interpreted as impossible for m≥4. The residual thresholds for two and three are one and zero. For m≥2 and common cap u, every integer in [−mu,mu] is attainable as a signed net with all m entries nonzero. This includes zero. Fixing the net preserves the endpoint divergence and permits reallocation without touching any other edge. It does **not** license recomputing cap classes after replacing a bundle by one ordinary edge.

## Two infinite families, not a finite table

Take n=2k+5. Both constructions use a return chord from B to A and n cells. Cuts separating the poles cost at least n+1. A local degree-three cut exposes every nonchord edge. The chord is the sole protected occurrence, yet neither family contains a nonempty four-edge-connected edge subgraph.

* **Parallel routes** (`fam_mixed_family`). Each midpoint gets two edges from A and sends one to B. Alternate (1,1,2) and its negative; the chord carries 2. Increasing the first input and output of the first route and the chord by one or two gives genuine NZ5 flows violating localization on that chord. There are at least n odd vertices.
* **Triangular cells** (`petals_separation`). Replace every midpoint by a triangle, with A attached to two distinct vertices and B to the third. The six oriented currents in a cell are alternating signs times (1,1,−2,−2,3,−1). There are at least 3n odd vertices. Every NZ5 solution, not just this example, has a magnitude at least three in **each** cell: otherwise conservation on its triangle would extend to an NZ3 on K4, already excluded in Phase 2. The number of edges needing the larger range is therefore unbounded. See also `petals_no_four`, `petals_many_odd` and `petals_forced_three`.

## What the computations establish

The eight-block ring has 33,958,962,247,430 seam assignments consistent with pairwise projections and common net flux. Only **9,309,644,397,784** close globally. These count signed interface choices, not every internal extension. The three branched skeletons have 96, 276 and 342 feasible skeleton assignments respectively. In each measured cell the projected skeleton relation is the entire 36-triple alphabet: the 782 and 1,232 local joining counts change multiplicities without excluding a balanced triple. This limits what these particular gadgets can demonstrate.

The perturbation and small-bundle sweeps found 2,608 qualifying witnesses. The 244 planar constructions and 1,074 single-edge Steinberg pins all passed. Full methods, seeds, histograms and limits are in the replay. These tests do not prove either Tutte conjecture. The remaining challenge is to control **which joint signed signatures** are available on arbitrary protected cores, not to infer feasibility from the separate projections.
