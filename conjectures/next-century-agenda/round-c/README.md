Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round C · Campaign XXXIV Phase 3

**Outcome B: no counterexample found.** Ready for independent review of
possible promotion, not a proof, a registration or a priority claim.
[Lean module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIVPhaseThree.lean)
· [replay](replay.py) · [verification](verification.txt) · [scope](firewall.md)

We keep the frozen CampaignXXXIII.PrefixCHCCSS. Write β for minimum backward
arcs, F for the minimum under every CHC step, γ for missing unordered pairs.
By [Phase 1](../round-xcviii/README.md) the universal prefix and terminal laws
are equivalent, not necessarily equivalent for a fixed graph. When F is finite
the terminal failure condition is 2(F−β) > γ−2β. Infeasible steps would be a
separate failure. No test below treats one expensive order as a lower bound.

## Kernel results

* **Saturation.** arc_deletion_preserves_valid works with the same ranking.
  Adding x→y to a missing pair is legal exactly when y cannot reach x in
  two steps. saturated_missing_two_paths and saturated_extension_exists
  formalize the maximality test and termination by the remaining arc budget.
  The [Phase 2 filter](../round-xcix/README.md) persists: outdegrees and
  reachability increase weakly, nondegrees decrease weakly. Hence
  prefixCHCCSS_iff_saturated_reduced is an iff on saturated strong graphs,
  order ≥4, nondeg < twice the outdegree everywhere and 4|A| ≥ n².
  **Primeness is not a hypothesis of that iff.** Closing directed-cycle
  substitutions does not eliminate all other quotients with unequal cells.
  A prime-only universal reduction has not been established.
* **Cycles.** unequal_cycle_closure_ge5 ranks the dependent sum of arbitrary
  passing cells by rotated cell and local rank, starting with a smallest
  cell. Only the last cell can pay an external backward charge. Two
  nonadjacent-to-last cells already cover twice that charge per vertex;
  these two and the first cell supply the required external rank. A zero
  minimum causes no difficulty. Local prefix budgets add because a global
  prefix intersects each cell in an initial segment. Combined with the
  four-cell theorem and deletion, this includes subgraphs obtained by
  omitting any selection of arcs. It does not settle powers as templates.
* **Circulant powers.** For k ≥ 1 on 3k+1 vertices, jump_mod gives exactly
  the modular differences 1,…,k. The graphs are strong, saturated and prime
  (power_prime), with outdegree, indegree and nondegree all k. To see why
  a module containing two vertices is everything, any two-step path between
  its vertices stays inside. Saturation therefore supplies an internal arc
  if necessary. An internal arc forces a consecutive pair; the vertex k+1
  beyond its start distinguishes that pair and forces the next pair.
  In natural order b(x)=max(0,x−2k); from 2k onward each vertex has k
  earlier missing neighbors. power_valid and power_counts give every prefix,
  B=k(k+1)/2, γ=k(3k+1)/2, and exact final CHC equality.
* **Quadratic gap.** quadratic_gap_family uses independent cells of sizes
  (t,4t,2t,5t), with all cyclic cross-arcs. For every t ≥ 1 the order is 12t,
  β=4t² and F=4t²+t⌈t/2⌉. With q=⌈t/2⌉ the attaining forward order is
  B[4t−q], C, D, A, B[q]. The D vertices bank enough missing pairs with
  early B to pay for A; each late B sees all D as nonneighbors.
  trace_order takes any actual ranking to reverse deletion counts.
  peel_free bounds every remaining cost below by min(a,c)min(b,d).
  peel_bound tracks deleted A,B,D counts before the first C deletion:
  deleted A ≤ twice deleted B, and that first C forces enough D deletions
  for the residual bound to pay. No enumeration premise enters Lean.
  Sorting transitive interiors forward in their existing slots makes their
  internal cost zero without changing any external cost or eligibility
  burden from other cells. Thus the same optima apply to transitive
  completions used in replay; their smaller γ needs a separate prefix check.

## Deterministic finite evidence

Run `python3 replay.py` with assertions enabled, Python 3.11+, standard
library only. Integer seed 1000031; ratios use fractions. Results count
runs, not distinct types except in the two censuses. Every reported optimum
uses exact DP or the stated lower and matching upper certificates.

| Saturated, strong, degree-filtered census | Types | Prime | F > β | Peak 2F/γ |
|---|---:|---:|---:|---:|
| 8 | 5 | 2 | 0 | 1 |
| 9 | 49 | 26 | 0 | 4/5 |

Isomorphism keys minimize adjacency bit rows over permutations within
sorted out/in degree classes. The order-eight enumeration extends all
6,583 six-vertex types by two vertices. For each old vertex the two new
neighbors contribute at most six to its filter score. Once seven vertices
are present, each missing direction lacking a two-path forces both links
through the last vertex. Remaining links are enumerated, then all tests
reapplied.

At nine, choose a minimum-outdegree pivot. Minimum zero contradicts
strong connectivity. Minimum one forces ≥6 in-neighbors, leaving at most
one missing neighbor. Its sole successor cannot point to any in-neighbor;
it must point to that missing neighbor, so its own indegree is ≤2, failing
the filter. Minimum ≥4 would force a regular tournament, impossible since
a triangle-free tournament is transitive. Thus d=2 or 3. Enumerate the
pivot's d successors O and remaining 8−d vertices R separately up to
isomorphism; try every in-neighbor subset I of R. No O→I arc is possible.
A missing direction inside R ending in I cannot be repaired via O or the
pivot. Every missing pivot neighbor must send to I and receive from O.
Each successor needs an out-neighbor in R since O has size d. The script
tries all links consistent with these necessary conditions, checks cross
triangles, then retests the full graphs. No order-ten census is claimed.

### Stress results and limits

* Exact last-vertex subset DP tests ordinary, final-only, all-step and
  full-prefix minima on every induced subset of the small inputs. Pair
  closure under external distinguishers tests primeness. Larger prime
  perturbations reverse the wrap arc (n−1)→0 in regular powers through
  order 265; saturation, connectivity, degree filter and primeness are
  checked afresh. The last k vertices in the original graph necessarily
  cost at least k+…+1; reversal loses at most one, attained in natural order.
* Restoring the missing arcs of the five XCIX engineered prime graphs
  gives saturated transitive four-cell completions, **not necessarily
  prime**. At 112 vertices β stays 700 while F rises from 706 to 707.
  One hundred damaged small examples are also greedily completed in
  varied deterministic orders. These are not all possible completions.
* All 22⁴ positive four-cell vectors are tested by a common count DP;
  13,200 have a positive gap. Sorting a cell internally is safe as above.
  Unequal powers on 7, 10 and 13 cells use both subset and weighted DPs.
  The latter check every residual count vector. C₇² and C₁₀³ show gaps
  up to 2 and 1 respectively. Cayley tests include the quaternion group,
  abelian products, and direct non-circulancy checks on the 4×4 torus and
  order-12 dicyclic examples by exhausting potential full-cycle automorphisms.
* Mixed towers through 256 vertices have exact additive ordinary lower
  bounds: for equal cells of size m the four-cycle adds m² arc-disjoint
  squares indexed (i,j,i,j), plus the independent internal lower bounds.
  Natural order realizes these and is checked at every prefix.
* **Peaks across exact benchmarks:** 2F/γ = **1**; F−β = **231** at
  t=21, order 252 (1764 to 1995); 2(F−β)/(γ−2β) = **1/7** among positive
  denominators. Zero-slack cases are checked directly, never interpreted
  as a numerical 0/0. These are sample maxima, not universal estimates.

The bottleneck remains simultaneous tight slack and expensive constrained
peeling. Saturated prime searches and general unequal modular quotients
both remain relevant. There is no claim that a smallest failure is prime.
