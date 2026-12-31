Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round LXXXIX | Where can a 5-flow need values 3 and 4?

**Outcome B: provisional Phase 1 pass.** The tested law survived. The universal claim remains unproved. No benchmark promotion. [Lean](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIPhaseOne.lean) · [priority check](firewall.md) · [six gates and Python replay](six-gate-audit.md) · [verification](verification.txt).

## One assignment on one graph

Give every edge its own index and an arbitrary reference direction. On a finite multigraph with no one-edge cut, ask for one integral circulation f with

    1 ≤ |f(e)| ≤ u(e),   u(e) = 4 if e belongs to a cut of size ≤ 3, else 2.

Call the edges with u=2 **protected**. A loop is protected, cancels in divergence, and may carry 1. Parallel edges are counted separately. Empty cuts are ignored: connectivity bounds in the source apply component by component. Equivalently a nonloop is protected if its endpoints cannot be separated by fewer than four edges. This does not require a four-edge-connected subgraph containing it. The law never uses a matching, six-cover or complementary current.

In the namespace `NextRiemannChallenge.CampaignXXXI`, `localized_implies_tutteFiveFlow` forgets the local bound. For a four-edge-connected graph, `four_iff_no_small` and `localized_iff_three` give the second projection `localized_implies_tutteThreeFlow`. Conversely when all edges are in small cuts the specification on that input is exactly ordinary NZ5. These are implications, not separate solutions.

## Two exact ways to attack the mixed case

1. **Signs before cuts.** `integral_box_criterion` proves integral interval feasibility for a prescribed zero-sum divergence. The proof minimizes total absolute discrepancy. From any deficit vertex grow a set of vertices reachable by transferring a unit inside the set. A surplus vertex would improve the minimum. Otherwise every crossing edge at maximality is saturated in the helpful direction, violating the cut test. Applied after choosing signs, `localized_orientation_cut_iff` gives exactly

       ∃ orientation, ∀ S,  #entering(S) ≤ Σ_{e leaving S} u(e).

   Complements give the reverse cuts. This is a specialization of classical circulation feasibility. The signs must be selected **once**. Optimizing each cut in isolation loses the problem.

2. **Residues before carries.** `reduceNZ` and `modular_lift` prove the ordinary equivalence, even preserving each given nonzero residue for nonzero modulus k. For k=5 let r be the representatives 1..4 of a modular flow. Write f=r−5t. The exact criterion `localized_fixed_residue_iff` is div r = 5 div t with binary carries t and, on every protected edge, t=1 precisely for r≥3. The ordinary lift does not enforce these pins. For five parallel edges the all-one residue flow has no localized representative, yet (1,1,1,−1,−2) works. This is `dipole_modular_obstruction` with `dipole_positive`.

## Two distinct failures of contraction

**Capacity.** Four protected parallel edges connect two poles, with n extra length-two paths in parallel. Each path midpoint gives a cut of size two. Contract the core and prescribe current 2 on each path. The quotient is feasible, but the lift needs 2n across four edges of capacity two. The cutoff is exact, not just a bound: `mixed_lift_iff_n_le_four` proves feasibility iff n≤4. The original graph has a different localized solution for every n.

**Nonzero support even with ample capacity.** Use JLPT's three K4 blocks and cross matching. The Lean proof verifies all 4,096 cuts and an Euler flow. Demand 1 modulo 3 at every vertex would force four sources, at most three being possible. Now join a hub to all twelve vertices by separate length-two paths. The 25-vertex, 48-edge graph has 24 protected core edges and 24 small-cut legs. Prescribe from hub to core

    b = (−2,1,1,1,−2,1,1,1,1,−2,1,−2).

The demand sums to zero. `hardPort_congestion_one` routes it with cap one if zeros are allowed. `hub_hard_ordinary` routes it nowhere-zero with cap three. Cap two without zeros is impossible by reduction to the JLPT boundary (`hardPort_no_two`). This is a **sharp fixed-boundary gap**. Yet `hub_easy_three` and `hub_lift_gap` exhibit the same host solving the law with different boundary data. Thus even a small outside assignment that extends to an ordinary NZ4 and passes the ordinary unsigned capacity test need not extend locally. Neither this nor the dipole proves the logical independence of the two universal projections.

## Attempts to falsify

The replay checks all 49,513 admissible labeled cases in its bounded census (29,336 mixed), 207 main fixtures, four additional ring fixtures, and all 1,024 Petersen triangle subsets with a protected chord. These include loops, disconnected inputs, terminal substitutions and high-connectivity cores. No global failure. The planar test checks integral heights, not just residues. A mod-three equal-color edge must jump by three, so height mod six bipartitions each monochromatic subgraph. The signed boundary-walk telescoping and obstruction lemmas are in Lean; the existence of a planar embedding and its dual cut classification are not assumed as kernel theorems. The 166-vertex Steinberg counterexample admits span three in the test. Neither bounded height success nor a failed proper 3-coloring proves a general result.

## Phase 2 falsification target

Search for **correlated forcing**, not one more impossible demand. Fix a protected core and record the entire set of exact integer boundary divergences realized by its nowhere-zero cap-two assignments. Independently compute the negatives of all boundary divergences realized by the outside network, balancing every interior vertex. Recompute cut types in the assembled graph first. A disjoint pair of sets on a bridgeless host is decisive: equality of opposite demands is necessary and sufficient by adding the vertex equations. Quotient only by symmetries acting on **both** sides. A single Petersen vertex port accepts all 36 balanced triples tested, and one deleted edge accepts all four magnitudes. Start instead with two or more dependent interfaces on the same outside block and several JLPT rings, retaining the signs, not just residues. Do not condition the counterexample on a selected orientation, boundary or modular flow.
