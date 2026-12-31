Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCVIII · Campaign XXXIV Phase 1 · Outcome B

**Advance to Phase 2, not a proof.** We test the literal
[CampaignXXXIII.PrefixCHCCSS](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIIIPhaseOne.lean):
one ranking, with three times the number of earlier outneighbors at most the zero-based rank at **each** step, and twice the backward count at most the missing-pair count on **each** initial segment. No split balance, revised multiplier or asymptotic slack.

## The main reduction

[Lean module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIVPhaseOne.lean) ·
[verification](verification.txt) · [priority boundary](firewall.md)

**The universal law is equivalent to imposing the CSS budget only at the end while keeping every CHC step.** This does not remove the requirement to use one common order.

1. Among orders satisfying every step, minimize the total backward count (`best_exists`, assuming a terminal witness exists).
2. Any induced prefix of this order minimizes that same constrained cost on its own vertex set. A better step-feasible prefix could replace it. All later vertices keep both their ranks and their earlier vertex sets, hence their costs (`splice_out`, `splice_cost`).
3. Whenever the prefix graph has a step-feasible order within its terminal budget, the minimizing prefix is therefore within budget too. Missing pairs do not depend on the order (`best_prefix_budget`).
4. Applying the terminal hypothesis universally proves `universal_terminal_iff`. In particular a smallest counterexample cannot fail merely at intermediate budgets. An individual terminal order can: `intermediate_failure` appends an isolate to a five-vertex bad order; the same graph has another, valid order. No fixed-graph converse is asserted.

**Phase 2 target.** For nonempty S let F(S) be the minimum step-feasible backward cost, infinite if no feasible order exists. It equals the minimum of F(S−v)+d⁺_S(v) over v with 3d⁺_S(v)<|S|; F(∅)=0. Seek a strongly connected graph where every eligible deletion exceeds the remaining budget. In a smallest failure the smaller terms are finite and already meet their budgets. Optimizing unconstrained feedback or finding a single eligible vertex does not answer this question.

## Structural results in Lean

* Both classical projections, including empty-carrier CSS; `prefixCHCCSS_hereditary_prefix` restricts the very same ranking. `topological_cut` concatenates across a one-way cut. `assemble` splits on reachability, including the empty and singleton bases. This yields zero cost for acyclic inputs (thus transitive inputs), and `prefixCHCCSS_iff_stronglyConnected` reduces the law to strong graphs of order ≥4 with no sources or sinks.
* `homogeneous_substitution` proves closure for complete lexicographic products. For outer position i and inner position j the rank is ni+j, and b and nd each split as n times the outer count plus the inner count. For each inner coordinate the outer contribution uses either the strict or inclusive outer prefix. Each inner contribution uses a full or current inner prefix. This accounts for prefixes that end inside a cell.
* `tower_order`, `tower_prefix`, `tower_sharp`, `tower_terminal`, `tower_optimal`: all recursive four-cycle powers, including the one-point zeroth power, have order 4^k, every outdegree (4^k−1)/3 and a prefix witness attaining 2B=γ. **No order does better**: at the next level, in addition to the four internal minima, there are n² arc-disjoint squares (0,i),(1,j),(2,i),(3,j). The proof works with gapped injective timestamps inside cells. The strict step and coefficient-three budget both fail already on the square.
* `strict_separation` imports the 53-vertex barrier. `css_optimal_bad_last`: two arc-disjoint squares certify a six-vertex optimum of two, but the last outdegree is two. `greedy_bad_budget`: a genuine minimum-outdegree peeling order has two backward arcs against three holes. Both graphs have good orders. `fixed_order_asymmetry` concerns one ranking under reversal, not nonclosure of graph feasibility.

### Unequal C₄ cells

Here is the additional ordinary argument, distinguishing its kernelized numerical step from the graph construction. For positive cell sizes rotate to put a minimum x first, with y,z,w following. **`least_block_rotation`** certifies a cyclic choice of last cell a, then b,c,d around the cycle, with 2b≤c+d and 2ab≤ac+bd. Use valid inner orders in the order b,c,d,a. Only the last cell has external backward arcs: 3b≤b+c+d pays the step. After h vertices of a the external budget is 2hb≤hc+bd by interpolation at 0 and a. Earlier prefixes have no external backward arcs. A missing cell leaves an acyclic template. Thus arbitrary four-cycle substitutions of passing graphs pass; the full Lean graph constructor above treats homogeneous products, and the unequal rotation arithmetic is separately checked.

## Deterministic search, not kernel premises

Run `python3 replay.py` with assertions on (3.11+, stdlib, seed 980031). Exact vertex augmentation and all degree-pair tie permutations give 1, 2, 6, 32, 317 and 6,583 types through six. Subset DP compares unrestricted, last-step-only, all-step and full-prefix minima, testing the terminal budget at each subset. The three Boolean gap flags compare successive costs; the fourth records equality with the half-budget. A cost gap need not be a feasibility gap.

* 1,392 targeted general cases through order 14 (circulants, nested blocks, deletions, maximal completions), 252 additional saturated glued cases, 105 and 465 single/double arc deletions from the seven- and ten-vertex powers. Targeted counts include possible repeats. Directed four-cycle sizes (1,4,2,5) force a cost increase when the last step is required; appending a universal sink moves the increase to the every-step constraint.
* 79,225 transitive-cell size vectors over the four-, five-, six-, seven- and ten-cell templates. Removing a last cell member can always choose its transitive maximum: this minimizes current backward cost and leaves an isomorphic residual graph. The separate rotation check tests 18⁴ size vectors.
* 1,800 mixed substitutions (transitive, independent, circulant, recursively substituted and saturated cells) up to 129 vertices, plus 200 larger perturbations. Every success has a checked order; these are not counts of all orders. The verifier recomputes each prefix from the actual arcs. Neither a failed heuristic nor a single bad ranking is treated as a graph refutation.

No graph-level failure was found. No universal proof, priority, logical independence, benchmark promotion or seat is claimed.
