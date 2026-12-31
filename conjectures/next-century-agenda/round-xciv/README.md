Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCIV · Alternating seam covers, Phase 2

**Outcome B: advance to Phase 3, without promotion.** No graph-wide
counterexample was certified. The [frozen law](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIIPhaseOne.lean)
has not been edited. It remains open. The most important distinction in
this round is between preserving *some* witness and preserving *particular*
matchings.

## The exact test

For an ordered Berge–Fulkerson (BF) cover, let Dᵢ consist of the edges hit
i times by its first three matchings. Phase 1 identified extension with
a binary circulation T equal to one on D₀ and zero on D₂. The other three
matchings already supply the residual Klein four-flow. The
[Phase 2 module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIIPhaseTwo.lean)
now proves the following equivalence in both directions.

> A fill exists exactly when every component of (V,D₁) has an even
> number of D₀ edges leaving it.

A shore is closed when no D₁ edge crosses it. The free incidence columns
are the two-endpoint indicators of D₁ over the binary field. An annihilating
functional is constant on the ends of every such edge, so its support on
the unit vectors is a closed shore. It evaluates the prescribed demand
as the D₀ cut count modulo two. The annihilator criterion proves sufficiency.
The atoms of the algebra of closed shores are components; subtracting a
proper nonempty closed subshore gives the component version by induction.
See `parity_fill_iff_closed_shore` and `parity_fill_iff_component94`.

**Correction to the proposed equivalences.** The D₀ and D₂ crossing
parities agree on *every* shore, and both equal the number of seam
vertices inside modulo two. The test is that this common parity be **zero**
on closed shores. The cardinality of each closed shore is automatically
even because all D₁ degrees are one or three. It is not a feasibility
test: `even_closed_shores_not_sufficient94` gives a counterexample.
Swapping the halves preserves D₁ and swaps D₀ and D₂, proving
`parity_fill_complement_iff`. These results need a BF cover, not a
conjecture.

## The universal reduction

`seamLaw_reduced_iff94` reduces the unchanged universal assertion to
connected simple non-Tait cubic graphs with minimum cut at least three.
The argument does not rely on independently choosing compatible solutions
of two capped graphs.

1. Assemble witnesses over the reachability quotient. Each component
   inherits the edge-deletion paths certifying bridgelessness.
2. Suppose a two-cut consists of a and b. Remove the two ends of a.
   On each remaining shore there are three ports: b and the two loose
   ends at the deleted vertex. The two original cut edges cannot share an
   endpoint in a bridgeless cubic graph. Keep b and join the two other
   pairs across the shores. The result has two fewer vertices.
3. Why no bridge appears: for a proposed cut, let m count its internal
   crossings on one patch and p count selected port ends there. Neither
   m+p nor m+3−p is one, by coloring the entire exterior of the old patch
   uniformly either way. Thus if m=0 all ports agree. For a singleton cut
   of the join, either both patches have zero internal crossings (giving
   zero or three links across), or exactly one patch has one crossing and
   all links agree across patches (forcing that patch's ports uniform,
   impossible). See `patch_bound94`, `port_arithmetic94`, `join_bridgeless94`.
4. Pull back labels along the two paired links and copy b onto a. Both
   restored stars see the three link labels. On that three-cut each
   matching crosses once by parity and double coverage, and each even
   row crosses evenly. Thus the pullback works without any independent
   permutations. This is `splice_lift94` and `reduce_two_cut94`, a
   smaller-instance implication, **not** an assertion that arbitrary
   prescribed shore covers glue.
5. Strong induction handles the two-cut and disconnected cases. A digon
   in a larger connected cubic graph exposes a two-cut; the two-vertex
   triple bundle is Tait colorable.

For a three-cut, `seam_threeCut_iff` requires witnesses on the two
vertex-capped shores agreeing on **all** port labels (six matching bits
and three even-row bits). Necessity is by restriction; sufficiency is by
pasting. This test is existential on both shores, not independent
nonemptiness. A Tait-colored opposite cap can copy each port's label onto
its color class. In particular `seam_triangle_expansion_iff94` handles
every expansion specified by the original and K₄ capped-shore
isomorphisms, in both directions. Two K₄ witnesses exhibit a fixed
mismatch even after front permutations. We do not conclude a reduction
to cyclic connectivity four.

## Connected obstruction and the four-matching boundary

On the 26-vertex Celmins–Swart 1 graph, `cel94_connected` proves reachability
and `cel94_cut_table` supplies twenty checks (ten shores and the
complementary designations). Every check gives (3,0,3) in order D₀,D₁,D₂.
This proves `cel94_noParityFill` and `cel94_noExtend` for **every**
permutation of one explicit cover. Another cover gives `cel94_hasASC`.
No enumeration of all graph covers is needed for these theorems.

* If a BF triple can be covered out to the whole graph with one more
  perfect matching W, then W contains D₀ and misses D₂. Its binary sum
  with the triple is a fill (`four_external_fill94`). W need not be one
  of the last three rows.
* If four covering rows can themselves be extended by appending two rows
  to BF, those last rows are disjoint, so the graph is Class One. The
  original front passes. Even then, a different front can fail:
  `eight_completion_boundary94` swaps rows 2 and 4 on eight vertices.
* On the non-Tait 52-vertex chain base, a displayed four-cover cannot be
  appended to BF, although the graph admits ASC. On Flower J₅, even the
  displayed first **three** rows of a four-cover cannot be retained in
  any BF cover. Six edges of a seven-cut are already saturated, leaving
  a single edge for three further odd crossings (`flowerFiveTriple_noBF94`).

These results settle the prescribed-witness shortcuts. They do **not**
settle whether index at most four implies ASC after arbitrary reselection.
In particular a minimal counterexample has not been shown to require
index five.

## Phase 3 target

Search for *graph-wide* interface rigidity. Determine whether a
three-port signature can be forced absent across every BF cover, and
whether joint restrictions persist after changing covers. The reversed
ring and branch in the [replay](replay.py) defeat pairwise tests on
fixed rows; changing just one block repairs both. The treelike family
admits a small closed set of signatures (external argument in the
[audit](six-gate-audit.md)). Neither phenomenon proves the universal law.

[Comparator scope](firewall.md) · [Build, audit and replay](verification.txt)
