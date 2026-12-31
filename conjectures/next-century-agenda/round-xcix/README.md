Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCIX · The price of a step constraint

**Phase 2, Outcome B for the unchanged PrefixCHCCSS search.** No refutation
found. Advance to adversarial Phase 3, not registration. One requested
auxiliary inference is invalid as stated below; the reduced domain does not
use it. The universal conjecture and both endpoints are not proved here.

## What the kernel checks

[CampaignXXXIVPhaseTwo](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIVPhaseTwo.lean)
uses the original Bool digraph and rank predicates. Write β for the ordinary
minimum backward count, F for its minimum under every CHC step, γ for
unordered missing pairs. We never subtract infinity: the strict deletion
statement is quantified over actual orders, and every proper deletion of
a minimum failure has a feasible optimum by Phase 1.

* **Minimality.** A smallest prefix failure is also a terminal failure.
  Otherwise take a step-optimal order. Every proper prefix can pay by the
  Phase 1 replacement theorem, and the whole order can pay by optimality.
  A one-way cut would allow concatenation. Thus the graph is strong, live
  and has at least four vertices. Appending an eligible v to any feasible
  order on its deletion costs d⁺(v) and adds nondeg(v) missing pairs.
  Consequently γ(G) < 2(F(G−v)+d⁺(v)). The residual slack is nonnegative
  but strictly less than 2d⁺(v)−nondeg(v). If nondeg(v) ≥ 2d⁺(v), eligibility
  is automatic and this is impossible. See minimal_counterexample_obstruction,
  excess and min_counterexample_reduced_iff.
* **Density.** Summing 3d⁺+d⁻ ≥ n gives 4|A| ≥ n², hence
  γ ≤ n(n−1)/2 − ⌈n²/4⌉. **Correction:** for eligible v this filter gives
  d⁻ ≥ n−3d⁺ ≥ 1, not d⁻ > d⁺. The directed square has d⁺=d⁻=nondeg=1
  everywhere (degree_inference_fails). This refutes the proposed deduction,
  not the conditional statement using additional minimality assumptions.
  That stronger conditional is unresolved. No search prunes on it.
* **Unequal four-block closure.** Put the blocks of sizes b,c,d,a in that
  cyclic order. Only the last block pays external backward cost. Choose
  a rotation with 2b ≤ c+d and 2ab ≤ ac+bd (zero sizes allowed). At h
  final-block vertices the extra charge 2hb ≤ hc+bd follows by linear
  interpolation. The edge counts and ranks are checked on the actual sum
  carrier with arbitrary good interiors, not a compressed proxy. A smallest
  failure therefore cannot be such a substitution with two or more nonempty
  cells, since each cell would be smaller.
* **Exact gap.** For transitive cells A,B,C,D of sizes 1,4,2,5, the order
  B,C,D,A costs four, the lower bound from four edge-disjoint squares.
  Only B or D can end a step order. For B, charge its two outgoing
  cross-arcs plus three disjoint squares avoiding it. For D, charge one
  plus four. The order A,B,C,D attains five and pays every prefix (γ=22).
  Thus β=4 < F_last=F=5 (the ticket lower bound needs only the final test).
  With a universal sink, β=F_last=4 < F=5. If the sink is early it adds
  at least one; otherwise the original final test applies. These are two
  strict comparisons on two graphs, not three distinct costs on one graph.

## Independent finite attacks

Run `python3 replay.py` with assertions enabled (stdlib, Python 3.11+).
No replay output is imported into Lean. The last-vertex DP minimizes on
subsets, adding d⁺ in the surviving set. It tracks ordinary, last-only,
every-step and prefix-constrained costs and rejects any infeasible induced
subset. A prefix witness cannot have lower cost than the step optimum.

* Generate every order-six type by arbitrary one-vertex augmentation,
  rejecting triangles and canonically relabeling within equal degree pairs.
  Repeat at seven with the exact degree filter (a new neighbor contributes
  0, 1 or 3), then strong connectivity. This is exhaustive because deleting
  one vertex always gives an earlier type. **One** type survives; ratio 6/7.
  Orders 8–16 use targeted maximal completions, not a census. Primality is
  checked by closing every pair under all vertices distinguishing members
  in either arc direction. A nontrivial module traps the closure of any
  pair inside it.
* Mixed unequal 5,6,7,8,10,13-cell cases use subset DP. Larger equal-size
  mixtures with independent, transitive, circulant and tower interiors and
  further arc deletions have 480 directly checked orders through 208 vertices;
  those are feasibility tests only. For transitive four-cell scales, sorting
  interiors in their existing slots removes all internal charges. The exact
  DP thus needs only counts. β is the minimum adjacent product: sample one
  vertex per cell, charge at least one backward edge per transversal and
  rotate to attain the bound.
* For deleted wrap arcs of regular circulants, the last k vertices of
  the original order-cost problem force at least k+…+1 in **any** order.
  Each deletion loses at most one, and natural order attains this lower
  bound. For joined 16-vertex towers the ordinary lower bounds add by
  restriction, and concatenation attains them.
* **Prime gap construction.** From four transitive cells remove consecutive
  internal arcs and the last-to-first links B→C and D→A. Verify strong,
  prime and degree filter directly. Lower DP ignores all internal charges,
  remembers the two exceptional sources and always discounts a missing
  link when its target cell is nonempty. This can only decrease costs and
  expand eligibility. Upper DP peels each cell from its end, so targets
  are present exactly when their cells survive. Count every opposite pair,
  missing consecutive pair and deleted cross-link for each prefix. Both
  optima agree across lower and upper DPs, even requiring prefix payment
  in the upper step DP. At 112 vertices β=700, F=706.

Across exact records max 2F/γ = **1** (tight tower joins), max F−β =
**98** (784 versus 882 on 14,56,28,70). These maxima need not coincide.
The 150-vertex filtered scale has gap 25. No ratio above one occurred.
Phase 3 should target prime filtered graphs with a **small ordinary slack
γ−2β and simultaneously large gap**. The threshold is 2(F−β)>γ−2β;
an additive gap alone is not the obstruction. A missing eligible vertex
is a separate feasibility failure. See [scope](firewall.md) and
[verification](verification.txt).

## Why the gap grows quadratically (paper argument, not a kernel claim)

For **every** t ≥ 1 on (t,4t,2t,5t) with independent or transitive cells,
β = 4t² and F = 4t² + t⌈t/2⌉. The replay checks t = 1,14 with transitive
cells; the following argument does not use the replay. Put q = ⌈t/2⌉.
Delete from the end: q vertices of B, all A, all D, all C, remaining B,
always deleting internal sinks. The first q cost 2t each and are eligible.
Each A costs 4t−q, with even the last having 11t−q+1 > 3(4t−q) vertices
remaining before deletion. The rest cost zero. In forward order (4t−q)5t
missing B–D pairs pay for all A-prefixes; each final B adds 5t missing
pairs against charge 4t.

Conversely, before the first C deletion, at the i-th A deletion with b,d
already deleted in B,D, eligibility implies 2b ≥ i+d. If A empties first,
then b ≥ q and B and A have paid at least 2tb+t(4t−b). Otherwise stop
immediately before deleting the first C. With a,b,d deleted we have a ≤ 2b
and 2d > 3t+a+b from C eligibility. The cross cost already paid is at least
2tb+a(4t−b)+d(t−a). The remaining transversal bound is
(t−a) min(4t−b,5t−d), also valid when a cell empties. Adding gives at least
4t²+tb+t(t−a), since d ≥ t. If b < q then b+t−a ≥ t−b ≥ q; otherwise
we are done directly. This explains the gap 98 without inferring any
universal bound from it.

Two further paper reductions narrow the next search. A directed cycle of
length ≥5 with good interiors passes: start at a smallest block and proceed
around the cycle. Only the last block pays cross cost, and each of its vertices
already sees at least two nonneighbor blocks as large as the first. The earlier
blocks also supply enough ranks for the step test. An empty cell breaks the
cycle into paths. This does not cover powers of cycles. Also, deleting arcs
preserves a fixed valid order: backward counts decrease weakly and missing
counts increase weakly. Thus a smallest failure can be chosen saturated; every
missing pair must then have two-step paths in both directions. In particular
the engineered prime examples, despite their gap, cannot refute the law:
they are deletions of passing four-block graphs. The next target should be
saturated prime graphs **not** accounted for by these closures.
