# Round LXXXII — Campaign XXVIII Phase 1: Three Complement Current Law

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Provisional Outcome C — GO TO PHASE 2, subject to independent referee.** Neither universal conjecture nor the reverse implication from their conjunction is proved. This is not a Master Seat, benchmark specification #5, or SSS+ promotion. The negative and positive finite certificates below are kept distinct from Lean kernel theorems. All 36 inherited Lean modules and 1,179 historical files remain frozen. Baseline `5eec685696caa9b20f168dde4704b5d63331d4ec`.

## Single candidate

Let G have a finite vertex set V and a finite set E of distinct edge occurrences with two distinct endpoints each, and three incident occurrences at every vertex. Parallel edges are permitted. Fix any orientation. Let `C(M)` be the linear subspace of `(Z/5Z)^E` of circulations vanishing on the perfect matching M (i.e. supported in its complementary 2-factor). Each component of a 2-factor independently carries a scalar in the field, including zero. Neither a common scalar across components nor a coherent balanced four-cover orientation is imposed.

The **Three Complement Current Law** asks: for every such bridgeless G, choose six perfect matchings M₀,…,M₅ (repetitions allowed) covering each edge exactly twice. In their six complement-current spaces choose fᵢ, at most three of them nonzero as functions, so the sum is nowhere zero. Formally,
```
∃ M : Fin 6 → Finset E, ∃ f : Fin 6 → E → ZMod 5,
  BFCover G M ∧ (∀ i, ComplementSupported G (M i) (f i)) ∧
  #{i | f i ≠ 0} ≤ 3 ∧ NowhereZeroFlow G (fun e => ∑ i, f i e).
```
The current used to establish the 5-flow is literally the sum of the layers belonging to the matching certificate, not a freely adjoined existential independent flow. The three-layer union must cover the graph, but a full-support union alone does not prove the existence of a nowhere-zero sum over this small finite field.

The carrier and conjectures in [CampaignXXVIIIPhaseOne.lean](../../../lean4_challenge/NextRiemannChallenge/CampaignXXVIIIPhaseOne.lean) use genuine finite types, `Finset` incidence and `ZMod 5`. Bridgelessness asks for an endpoint-to-endpoint walk after deleting that particular edge occurrence, even in a disconnected graph. The selected candidate is `ThreeComplementCurrentLaw`; the parametric formulation `ComplementCurrentLaw k` allows a sharp calibration at k=2 without moving the selected threshold. Edge reorientation changes only the signs of currents and preserves the certificate predicate exactly.

## Anti-strawman screen and exact kernel theorems

1. Reject the unweighted sum of all six oriented complements before selection. Each edge receives four signed units, so an integer nowhere-zero sum takes only ±2 and ±4. Dividing by two gives an integer 3-flow; at each cubic vertex the magnitude-2 edge balances the other two unit edges. Choosing the vertex sign by the direction of that edge partitions the vertices into two classes, every edge crossing the partition. Thus this restriction fails even on the nonbipartite, Class-1 graph K4. Reduction mod 5 cannot avoid this obstruction because these four-unit sums are divisible by 5 exactly when zero.
2. Reject a global pair-label decoder and a requirement that all cycles within a selected 2-factor use a fixed magnitude: they remove genuine independent component currents. Ulyanov's oriented 6-cover and weighted-current antecedents are credited in [firewall.md](firewall.md), not repackaged as new general theorems.
3. The native Hall orientation proof `twoRegular_signed_flow` uses a double count on the vertex/edge incidence bipartite graph to choose a distinct incident edge at each vertex, which orients every two-regular occurrence subgraph. This is valid with parallel edges and no assumption of connectedness. From two disjoint perfect matchings A,B the remaining edges C are a perfect matching; duplicate A,B,C, and take one signed circulation of E\A and twice one of E\B. On edges with just one contribution it is nonzero; on their overlap ±1±2 remains nonzero mod 5. Conversely at most two active layers force the omitted matching intersection empty (one active cannot cover the edges in its own matching). Thus `activeComplementWitness_two_iff_classOne` is exact, including the empty case. `classOne_activeThree` proves unconditional Class-1 survival.
4. `petersenMatchingExhaustive` derives the six possible matchings from ten vertex incidence equations by case splits, with no external search oracle; `petersenNoDisjointMatchings` checks their intersection. The explicit three currents (all six constituent cycle coefficients nonzero), six matching cover, and edge-deletion paths prove `petersenThreeSharp`. `twoComplementCurrentLaw_refuted` refutes k=2 universally at universe 0. The multigraph with two vertices and three distinct parallel edges supplies an additional native sanity witness.
5. `fixedCover_not_arbitrary_pair` gives a genuinely incompatible pair: K3,3 with duplicated cyclic-diagonal matchings and a nowhere-zero 5-flow with matrix rows (1,1,3),(1,3,1),(3,1,1). Every current in any of the six corresponding complement spaces has equal values on edges (0,0) and (1,1); hence every sum does too, but the specified flow takes 1 and 3. This refutes arbitrary-pair compatibility even with **all six** spaces.
6. Flower J5 has a concrete valid six-cover with an obstructed selection of three matchings. Conservation propagates a scalar up each actual component. Nine edges enforce three nonzero coefficients x,y,z and x±y, x±z, y±z nonzero. There are only two classes of nonzero residues modulo sign in Z/5Z, so impossibility is exact; `flowerJ5_fixedTripleObstruction` is the native graph theorem, not failure of a heuristic. Other selected triples can succeed: `flowerJ5ActiveThree` certifies a different triple of that very cover.
7. `flow_cut_balance`, `flow_zero_of_bridge`, `nowhereZeroFlow_bridgeless` and `bfCover_bridgeless` additionally certify the exact edge-deletion semantics by conservation across a reachability cut. `activeComplementWitness_iff_nonvanishing` proves conservation of the sum is automatic; hence the only extra arithmetic test on the sum is its nonvanishing.
8. `g52aActiveThree` and `g52aBF` kernel-certify the explicit HoG 57278 coupled witness, while `g52aBridgeless` checks all 78 edge-deletion detours. The PCC negative test remains a separate finite boundary-CSP replay, in addition to the cited independent prior proof.

## Computational crucible

The [six-gate audit](six-gate-audit.md) contains the full self-contained exact replay with literal edge-occurrence and matching certificates, and all finite search transcripts. Both primary 52-vertex counterexamples, checked against the article construction, House of Graphs adjacency records and independently archived edge lists, have coupled witnesses; the exhaustive Petersen-coloring boundary check is negative on exactly those same graphs. No pointwise implication to Petersen colorability is possible. This does not assert formal independence of universal conjectures.

The first Szekeres cover was a serious warning: its entire six-space span contains no nowhere-zero current, not merely no three-active one. Retaining the exact existential quantifier over the cover, a diversified search found another cover (seed 5) with a three-active witness. Neither negative test is misreported as a graph-wide refutation. The stronger claim that any fixed cover has a suitable triple is false. The exact finite scope and solver evidence are separate from the Lean proofs.

## Phase 2 target

Keep k=3, the same carrier and all quantifiers. Systematically target **all-cover** failure, not a fixed-cover failure: enumerate distinct cover orbits and use finite-field hyperplane obstructions (opposite-sign constraints and singleton coefficients), especially graphs with few six-covers, high cyclic connectivity, dot products, permutation and non-Petersen snarks. Attack the existential reverse implication from both pillars and the precise relation to oriented (2,4,4)-covers; no proof of their non-equivalence is claimed. The two-layers characterization, exact fixed-cover obstruction and PCC counterexamples justify advancement of this restricted research question, not a theorem of universal validity or priority.
