Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCVI | Specification #7: AlternatingSeamCover

**Original, Open*, 3-Phase Crucible Verified.** Referee-authorized benchmark
registration only. The universal assertion remains unproved. This does not
assign an SSS+ seat or establish priority, strict logical strength or
independence. Specifications #4 and #6 remain Open*; #5 remains refuted.

## The statement in 72 lines

[AlternatingSeamCover.lean](../../../lean4_challenge/NextRiemannChallenge/AlternatingSeamCover.lean)
has two targeted Mathlib imports and no proofs or project imports.
Vertices and edge occurrences are separate finite types. Parallel edges
retain their identities. At a vertex we add the numbers of selected source
and destination incidences, counting loops twice. No cut may have exactly
one edge. A loop at a cubic vertex would leave a singleton cut, so the
cubic conjecture needs no looplessness assumption.

Choose six ordered perfect matchings covering every edge exactly twice.
For each edge let a count its memberships in the first three rows. Choose
three even subgraphs with edge counts b. The allowed pairs (a,b) are
**(2,0), (0,1), (1,1), (1,2)**. This is a constraint on one simultaneous
choice, not an arbitrary pairing of independent covers.

## What the bridge certifies

The [sanity module](../../../lean4_challenge/NextRiemannChallenge/AlternatingSeamCoverSanity.lean)
translates Boolean rows to finite subsets and back. The raw graph and the
frozen cubic carrier round-trip on the admissible domain. The equivalence
of cut and alternative-path definitions uses finiteness; we never treat
an arbitrary graph as cubic. The endpoint bridges include a separate
dart-count argument for noncubic graphs. The frozen Fan–Raspaud predicate
is graph-local, so its universal closure is written out.

* The six rows project to Berge–Fulkerson (1971); the first three have
  empty triple intersection, giving Fan–Raspaud (1994).
* Add the seam a ≠ 1 as the fourth even subgraph. Take the symmetric
  difference of the first four as the fifth. Every edge now occurs twice.
  This gives the cubic five-row conjecture. The frozen dart expansion
  and projection give the general Celmins (1984) / Preissmann (1981)
  endpoint, allowing isolates, degree two, loops and parallel edges.
  Reindexing the finite vertex set through a lifted finite ordinal keeps
  both original universe parameters without assuming they coincide.
* `spec_reduced_iff` suffices to test connected simple loopless non-Tait
  cubic graphs with every nonempty cut of size at least three.
  `spec_minimal_counterexample_iff` gives existence of a reduced witness
  on failure, not uniqueness or a claim that every counterexample is reduced.
* For a fixed BF witness, extension amounts to an even fill containing
  all a=0 and no a=2 edges. Each a=1 component must contain an even number
  of seam vertices, **not** merely an even total number of vertices.
  Triangle expansion is reversible via the certified cubic caps.

## Evidence by phase

| Phase | Kernel conclusions | Separate finite evidence |
|---|---|---|
| [XCIII](../round-xciii/README.md) | Petersen passes, but neither two even rows nor forcing b=1 at a=1 works on it. Diagonal avoidance is equivalent to Petersen coloring. A particular five-cover of two tetrahedra cannot be paired in any order. | Classic, expanded and post-Petersen examples passed. |
| [XCIV](../round-xciv/README.md) | Component parity, reduced domain and triangle invariance. One connected Celmins–Swart cover fails in every order; a different one passes on the same graph. | Exhaustive cover distributions on selected examples and open-pole tests. |
| [XCV](../round-xcv/README.md) | Every crossed chain of order 52+8k passes despite no Petersen coloring. Arbitrary binary sums and reversed fusion of the specified Petersen fragment give unbounded reduced witnesses. The general five-row bridge is formal. | All seven ordered keys occurred at all 518 tested vertices; all 18 original network instances passed after allowing changed covers. |

The two non-extension results concern fixed witnesses. They do not
separate the universal conjecture from a conjunction of endpoint laws.
No finite replay is used as a Lean premise. The historical Python screens
are cited from their original rounds, not counted again as fresh evidence.
See the [priority boundary](firewall.md) and [audit transcript](verification.txt).
