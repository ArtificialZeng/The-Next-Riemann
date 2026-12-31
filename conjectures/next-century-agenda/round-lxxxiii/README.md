# Round LXXXIII — Campaign XXVIII Phase 2: cut gluing and the infinite Flower family

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome C — provisional Phase 2 pass, recommended for Phase 3 adversarial review.** No all-cover counterexample to the exact frozen ThreeComplementCurrentLaw has been found. The law has not been proved universally, and no implication from the bare conjunction of the two classical conjectures has been proved or disproved. This is neither a new numbered benchmark specification nor a Master Seat or SSS+ promotion.

Baseline: `3eb5f24fbc1e43106f7a6907ddecf2c0902c24ae`. The candidate, native edge-occurrence carrier, bridgeless quantifier, field ZMod 5, and threshold 3 are all unchanged. Phase One and all 37 inherited modules remain byte-identical.

## Axis 1 — cuts: the exact obstruction is a joint signature, not merely a cut size

The new [Lean module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXVIIIPhaseTwo.lean) defines incidence cut edges and the outward signed current on each actual edge occurrence. Summing the conservation law over a shore yields zero for each individual layer; a 2-cut therefore has opposite outward values. The incidence double count gives for each matching M and shore S

```
|S| = 2 |M internal to S| + |M crossing S|,
3 |S| = 2 |E internal to S| + |E crossing S|.
```

A 2-cut is met in zero or two edges by each perfect matching; on a 3-cut the intersection is odd, and in a six-cover the six rows together meet the cut exactly six times. Every row therefore meets exactly one of the three edges, and each edge has two matching labels. This supplies the exact match-mask constraints, not the missing simultaneous current compatibility. `equalFiberCounts_align`, `threePort_pairPartitions_align` and `portMatchingSignatures_align` prove that matching-only port labels can always be aligned by one permutation when both covers have the exact two labels per port. The native `threeCutCaps_matching_align` theorem applies this result to arbitrary covers of the two actual capped graphs. Current alignment is an independent additional constraint.

### Native gluing theorem

`CutSideWitness` imposes the original matching incidence, double-cover multiplicities, current support, conservation and nonvanishing locally at every edge touching the shore; the same allowed active index set I is fixed on both shores. `compatible_cut_gluing` assembles the two sets of six rows into an actual witness on the original graph if membership in each matching and raw oriented currents agree on every crossing edge. `compatible_signed_cut_gluing` states the equivalent opposite-outward-sign condition. `activeComplementWitness_restrict` gives the local restriction of a global witness.

For a 3-cut, `threeCutCap` contracts the opposite shore to a single cap vertex, retains each touching edge occurrence separately, and proves exact degree three and looplessness. `threeCutCap_bridgeless` contracts edge-deletion walks and hence preserves bridgelessness. `capWitness_to_side` translates native certificates on the capped graphs to the local witnesses and `threeCutCaps_glue` performs actual cap-to-cap gluing under compatible matching/current data. This is a **conditional cut reduction**, not a theorem that every pair of capped graphs admits compatible witnesses.

`witness_index_permutation`, `witness_common_scale`, and `orientedIso_witness_iff` verify simultaneous cover relabeling, common nonzero field scaling and incidence-preserving vertex/edge bijections. Together with Phase One's edge-reorientation invariance, the choice of initial edge orientations is auxiliary. Different component rescalings may be possible, but they can introduce internal cancellation; common scaling is sufficient, not necessary.

### Exact failure of marginal compatibility

The three-port row theorem `boundaryRow_complete` derives each row as (0,a,-a) in its omitted-port ordering. A pair of abstract boundary arrays with one omitted port per row, parameters (1,2,3) versus (2,3,4), have identical nonzero aggregate port currents (1,3,1), but no row relabel preserving the prescribed mask and common unit can identify them (`aggregate_cut_data_insufficient`).

More decisively, `petersen_multicut_marginals_not_joint` supplies a native Petersen graph, fixed six-cover and fixed three selected layers. Two separate actual feasible witnesses realize boundary data at disjoint vertices 0 and 2, but no witness realizes both simultaneously. Three local conservation equations force the three row values on edge occurrence 7 to be 0,-1,1. Thus the aggregate vanishes there, contradicting nonvanishing. The exact exhaustive finite scan yields 48 possible labeled boundary arrays at each of the two vertices, only 200 joint pairs, rather than the Cartesian product of size 2,304. This is a genuine constraint correlation, not graph-wide refutation: each marginal witness, and the candidate on Petersen, still exists.

## Axis 2 — exact all-cover gauntlet

The separate [six-gate audit](six-gate-audit.md) includes exhaustive enumeration of perfect matchings and unordered six-cover multisets, then exact finite-field feasibility for every indexed triple (with sound caching only for identical multisets of selected matchings). It also contains source-pinned hard-graph witnesses, graph-isomorphism/graph-integrity checks as applicable, and multi-cut reconstructions. Across 42 graph construction cases (14 complete, 27 hard, 3 archive, with two overlaps; no claim of pairwise nonisomorphism), every graph tested has an existential witness; failed rows and fixed covers are retained, not discarded.

The complete audit covers 23,772 unordered six-cover multisets on 14 graphs, 475,440 indexed triple decisions (207,668 satisfiable and 267,772 unsatisfiable; exact multiset cache evaluates 169,707 distinct selected triples). Exactly 450 fixed covers fail all twenty triples. The key quantitative counterexamples to a stronger fixed-cover law are Flower J7 (126 failing covers out of 13,776) and Double-Star (324 out of 7,484). In particular, ordinary existence of a Fulkerson cover does not make its chosen complement space sufficient at threshold three. Two independent exact DFS implementations agree on the complete histograms of the difficult cases. For high-order graphs, an explicit successful witness suffices to establish graph-level positive existence; untested covers are not claimed enumerated. Both source 60-vertex constructions pass (with separate exhaustive multipole PCC-negative checks); the archive-pinned 68-vertex and both 112-vertex counterexamples also have coupled witnesses. The two archived 112-vertex covers fail every triple but a verified cover walk finds a passing cover for each, at 45 and 156 distinct covers, respectively.

## Axis 3 — unconditional all-order Isaacs Flower theorem in the kernel

`flowerFamilyExactlyThree (m : ℕ) (hm : 2 ≤ m)` proves, for the standard Flower J_(2m+1),

```
Bridgeless (flowerGraph (2*m+1) ...) ∧
¬ ClassOne (flowerGraph (2*m+1) ...) ∧
ActiveComplementWitness (flowerGraph (2*m+1) ...) 3 ∧
¬ ActiveComplementWitness (flowerGraph (2*m+1) ...) 2.
```

The actual carrier is column × {center, three leaves}, with three spokes and three outgoing rail occurrences per column, and the seam swaps the last two rails. The kernel checks simplicity (equal unordered endpoints imply equal edge occurrence), connectedness, and exact 4n vertices/6n edges. A structural five-edge detour at each edge verifies bridgelessness. The classical non-Class-1 mechanism is independently formalized: any perfect matching meets each rail cut in one edge on an odd flower. For a hypothetical three-color decomposition, each column forces a derangement between rail-color permutations. Such permutations have equal parity, while the seam transposition flips parity. No finite-order enumeration is substituted for the all-n argument. The native theorem establishes the stated bridgeless/non-Class-1 conditions and simple connectedness; cyclically-4 connectivity/girth-five of the standard odd flowers is classical, not independently proved in this module.

**Uniform current construction.** A rail state lists (two matching labels | three mod-5 current entries) on each of three rails:

| State | Rail 0 | Rail 1 | Rail 2 |
|---|---|---|---|
| P0 | 34 / 224 | 05 / 040 | 12 / 200 |
| P1 | 05 / 024 | 12 / 200 | 34 / 240 |
| P2 | 23 / 220 | 04 / 044 | 15 / 200 |
| P3 | 04 / 020 | 15 / 204 | 23 / 240 |
| P4 | 25 / 220 | 03 / 044 | 14 / 200 |

For n=2r+5, take P0,P1 repeated r+1 times followed by P2,P3,P4. At a leaf the spoke has the complement of its incoming and outgoing two-label masks, and its current is outgoing minus incoming. The seam swaps the prescribed two rails. Six local transitions (the seam P4→P0, P0→P1, P1→P0, P1→P2, P2→P3, P3→P4) each have exact local matching partition, component support, Kirchhoff current sum and edge nonvanishing. These six small tables are checked by the kernel independently of n. The index/transition induction then transfers them to every odd n, with all three other layers identically zero. `flowerOddBF`, `flowerOddIsFlow` and `flowerOddActiveThree` prove the native full certificates. Phase One's exact threshold-two iff ClassOne gives the lower bound. `flowerAllOddExactlyThree` and the user-indexed `flowerFamilyExactlyThree` close the entire family, not just sampled J5/J7/J9.

Ulyanov already constructs oriented BF covers for the entire Flower family in [arXiv:2501.05348v3](https://arxiv.org/html/2501.05348v3), Theorem 2.1. The theorem here is the exact three-active **ZMod 5** refinement and its native formal certificate, not a claim to have newly proved BF or o6c4c on Flowers.

## Axis 4 — hyperplanes and the fixed-cover threshold

`CurrentSpace` is an actual Mathlib submodule of the six labelled vector of currents, imposing support, conservation and zero on inactive indices. Each edge evaluation of their sum is a linear map to ZMod 5; `edgeHyperplane` is its kernel. `active_iff_hyperplanes` is an exact reformulation of the frozen witness, not a change of definition.

`edgeEvaluation_nonzero_iff` proves properness of each individual kernel exactly when some allowed complement contains the edge. The forward direction uses the constraints; the reverse uses Phase One's actual signed 2-factor orientation. Any three distinct allowed indices make every edge evaluation nonzero by the exact double cover. But `flower_proper_hyperplanes_cover` proves that proper hyperplanes on an actual J5 chosen triple still cover the entire space.

The field-specific bound is sharp in arbitrary vector spaces: `five_hyperplanes_do_not_cover` uses induction and the six projective directions on the line spanned by two vectors. Each nonzero row pair excludes at most one direction, so five or fewer nonzero forms leave a direction. In contrast `pencil_each_proper` and `pencil_covers` give the six genuine linear hyperplanes filling F5². This algebraic threshold alone is not a graph-wide counterexample.

The main fixed-cover calibration `badFlowerFixedCover_exactSeparation` is an actual Flower J7 six-cover. Its exact active-cardinality-four circulation witness is checked directly. For every selected layer, local conservation reduces arbitrary currents to the two component variables of its 2-factor, and each of the twenty three-layer selections has a short exact unsatisfiable core with at most five field variables. Thus none of the three-active selections works for that cover. The all-odd theorem simultaneously gives a different passing cover on J7. This separates thresholds on fixed covers without claiming any separation of existential graph-level universal laws.

## Scientific adjudication

The frozen candidate survived the four axes at their tested scopes and gains independently meaningful exact results. It cannot be reduced to arbitrary independent flow and cover witnesses, independent local edge nonvanishing tests, or independent cut marginals. Neither the new conditional gluing theorem nor the Flower family theorem establishes that BF plus Tutte's 5-flow implies this law.

Phase 3 should prioritize *all-cover* obstruction search under multiple correlated cut signatures, more oddness-4 and high-cyclic-connectivity examples, exact induced cut compatibility after simultaneous row relabeling, and a possible genuine implication from existing oriented-cover conjectures. The updated [primary-source firewall](firewall.md) identifies the closest comparators, does not assert worldwide priority, and quarantines the already-refuted PCC and claimed CDC/Hadwiger results.
