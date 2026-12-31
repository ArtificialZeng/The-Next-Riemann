<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->

# Specification #5 retraction · 31 December 2026 UTC

**REFUTED.** We withdraw the open status and universal proposal for ThreeComplementCurrentLaw. We preserve [the original 79 lines](../../../lean4_challenge/NextRiemannChallenge/ThreeComplementCurrent.lean) exactly. [Kernel proof](../../../lean4_challenge/NextRiemannChallenge/ThreeComplementCurrentRefutation.lean) · [Independent replay](six-gate-audit.md) · [Build transcript](verification.txt).

## Two distinct failures

Number the Petersen graph by outer cycle 0–4, spokes i to i+5, and inner step two. Replace each selected vertex by a triangle, one old edge per corner. Each operation adds two vertices and three edges. The Lean edge tables keep old edges 0–14 in lexicographic order. For each selected vertex in increasing order, assign the incident edges in increasing index order to the old vertex and the next two fresh vertices. The three new edges are opposite the respective corners and directed cyclically.

* **G22**, expanding {1,3,4,5,6,7}: the active threshold is exactly four. The graph is simple, connected and bridgeless. The first computation and the independent arm64 reproduction counted zero successes for three rows and 384 assignments for four. The kernel rules out three and exhibits four. This is the smallest failing *order in this expansion family* by the independent subset scan, not a global minimality theorem.
* **T(P10)**, expanding every vertex: the referee's stronger obstruction rules out **every natural budget**. There are only six rows, and even the unrestricted sum cannot work over ℤ/5. A separate six-matching double cover and a nowhere-zero 5-flow both exist on this same simple connected bridgeless graph. Thus the graphwise conjunction does not suffice. This is not a refutation of either classical conjecture.

## Why no alternative cover can rescue the graphs

Each matching uses at most one internal triangle edge. The three edges need six uses in total, so all six rows must use one each. Equivalently, the three external ports have six total uses and every row must cross an odd number of times, hence exactly once. The proof uses this three-cut form. Contraction gives six Petersen perfect matchings. By the frozen matching exhaustion, each is one of six types. For every distinct pair of types i,j there is an edge used by exactly those two types. Hence their multiplicities satisfy cᵢ+cⱼ=2, forcing all six multiplicities to be one. The opposite triangle edge is forced by the external choice. This treats repetitions as legal inputs, rather than excluding them by assumption.

## What the finite certificate proves

On the unique lifted cover each row has two complementary cycles. Kirchhoff balance propagates a signed value along each cycle. Finite decreasing-depth certificates prove that *every* supported flow has the stated two-parameter form, including zero cycles. Thus twelve scalar coordinates suffice. At an expanded star, the three cyclic internal values can be written a+b,b+c,c+a; the signed outward differences follow by conservation. All six values avoid zero exactly when a²,b²,c² are pairwise distinct, hence exhaust {0,1,4}. This is a local constraint; the contradiction requires the simultaneous global test.

The kernel test is independent of the replay's search strategy. Normalize the first scalar to 0 or 1 by a single common nonzero multiplier. Enumerate the next three scalars. For each prefix, natural-number bit planes represent the last eight coordinates in radix five. Modular convolution combines signed values, and intersection imposes every edge test. On G22 also require some three silent rows. The mask proofs need only show that every real witness would set a surviving bit. All final masks are zero by kernel reduction. This one-sided certificate does not rely on an external solver or on an empirical count. The all-budget contradiction on T(P10) uses no sparsity mask.

## What the earlier review missed

The 101-instance Phase III test was an existential screen, not an exhaustive search over cubic graphs. Standard hard-snark selections emphasize girth at least five and cyclic connectivity at least four, excluding the very triangles at issue. Some tests also involved cuts; we do not claim every archived graph was triangle-free. The missing systematic stressor was repeated three-port replacement by a triangle. Closing its shore by a cap produces K₄, which is Tait-colorable but **not bipartite**. The Phase III bipartite opposite-cap extension theorem therefore does not apply. Local port compatibility does not imply simultaneous compatibility at many vertices.

All prior kernel theorems remain true: the projections were implications, the examples and infinite families had restricted domains, and the symmetry and connected-reduction results never asserted universal existence. Both counterexamples are connected. The reviewed mistake was the assessment of the conjecture, not a change of definition or a failure of the kernel.

The seven-modulus witness is a control, not a replacement law. No restriction to cyclically four-edge-connected graphs, no triangle-free or girth-five proviso, and no change of modulus is made. Any such proposal must start again at Phase 1. Specification #4 and all historical seats are unaffected.
