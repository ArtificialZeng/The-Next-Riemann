Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# XCIII · Alternating seam covers — Campaign XXXII, Phase 1

**Outcome B: advance to adversarial Phase 2 only.** No graph-wide counterexample
was found. The universal assertion is unproved. No benchmark number or tier
is assigned. This is not a change to refuted Specification #5.

## Main finding: a single parity obstruction, not a residual flow search

Fix an **ordered** Berge–Fulkerson cover. Write Dᵢ for edges in exactly i of
the first three matchings. In the [Lean module](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXIIPhaseOne.lean)
the following equivalence holds for that very cover, not just after
reselecting or permuting the six rows:

> Three admissible even rows exist iff there is an even subgraph containing
> all of D₀ and none of D₂.

**Proof.** Let x,y,z be the three sought edge indicators over F₂. Their
sum t has the prescribed values. Conversely, the last three perfect
matchings, with indicators p,q,r, give the pair (u,v) = (p+q,q+r).
Both coordinates are even, since each matching hits a vertex once.
The pair vanishes exactly when p=q=r. All three cannot be 1 by double
coverage. All three are 0 precisely on D₂. Given t, put

    x = t + v,     y = t + u + v,     z = t + u.

The rows are even. On D₂ they vanish. Off D₂ they are not all equal.
On D₀ their sum is odd, forcing exactly one hit. This proves the original
rule with no further compatibility requirement. See
`extension_iff_flow_and_fill`, `automatic_four_flow`,
`extension_iff_parity_fill` and `alternating_seam_iff_parity`.
In particular, residual four-flow feasibility alone cannot filter BF covers.

**Component form (elementary derivation used in Python).** For every connected
component U of (V,D₁), the number of D₀ edges leaving U must be even.
Indeed the free D₁ bits cancel when the vertex equations are summed over U.
Conversely put zero on all non-tree free edges and solve leaf-to-root in
each spanning tree. Exactly the component test remains at each root,
including isolated vertices. The Lean equivalence above ends at the binary
circulation, not this algorithm. D₀ and D₂ have the same cut parity, since
their union is even. Complementary triples thus pass or fail together.

## What the seam gives

The frozen carrier distinguishes edge occurrences. Finsets are Boolean
membership rows, not simple-graph edge pairs. Loops would count twice in
the degree; a loop leaves a singleton cut at its vertex
(`loopless_of_cubic_cuts`). The inherited loop-free carrier therefore
loses no bridgeless cubic inputs. Its edge-deletion path definition of
bridgelessness is the usual one: a singleton cut forbids the path, and
the reachable shore after a failed deletion yields that singleton cut.

At every vertex the multiplicities are 111 or a permutation of 012.
So C₃ = D₀ ∪ D₂ is even, alternating, and properly two-edge-colored
on its support (digons allowed). Set C₄ = x+y+z+C₃. The five rows cover
each edge twice; C₃ ∩ C₄ = D₂ and C₃ minus C₄ = D₀.
The first three matching rows are a Fan–Raspaud triple. The pair
(x+y,y+z) gives the requested Klein flow, with zero extension on D₂.
The universal Lean projections concern the **cubic** carrier; this round
does not formalize a reduction from general graphs.

## Why the diagonal strengthening fails

Require each designated matching to miss its corresponding even row.
Label an edge by the two three-bit membership masks. There are 15 allowed
disjoint pairs: three with first weight two, three with first weight zero
and nine with first weight one. At a vertex the first masks partition
the three positions and the second masks XOR to zero. Exactly ten unordered
stars are possible. With the explicit P₁₀ dictionary in `firstCode` and
`otherCode` they are precisely the Petersen stars. Conversely a Petersen
edge-map pulls back the displayed disjoint template because it bijects
each three-edge star. Thus **ExactC3Avoid iff PetersenColorable** in Lean.
The frozen noncolorability result for `g52Chain 0` and a new positive
seam witness on that very graph give strict separation, not just a
computer search that failed to find the diagonal.

## Why choosing the witnesses matters

* A five-row double cover on two tetrahedra has a triangle in every row.
  No row permutation supplies the alternating seam. Both tetrahedra
  themselves have Tait colorings.
* On the 18-vertex Blanuša instance `bad93Graph`, the D₁ component
  {5,10,11,12} has three outgoing D₀ edges (indices 4,19,21).
  The designated triple fails even though deletion of D₂ is bridgeless
  and an explicit residual four-flow exists. The kernel independently
  checks XOR elimination and derives `bad93_no_parity_fill`.
* Twenty disjoint copies rotate that obstruction through all 20 choices.
  One fixed unordered BF cover fails every permutation, although a different
  cover works on the same graph. The kernel example is **not connected**.
  The replay also finds two such covers on connected Celmins–Swart 1.
  None of these is an existential counterexample or an independence proof.

**Phase 2 target:** can every BF-admitting graph select a cover and a
triple for which every D₁ component passes the parity test? Attack
graphs with few inequivalent BF covers and correlated cut interfaces.
After a gluing, recompute components: a local odd boundary can disappear
when components merge. A refutation requires exhausting every possible
cover, not just port names or one orbit.

[Finite tests and audit](six-gate-audit.md) · [Priority screen](firewall.md) ·
[Verification](verification.txt) · [Replay](replay.py)
