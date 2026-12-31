# Round XCIV — exact parity and matching-index comparator firewall

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Scope (31 December 2026 UTC).** Live searches for matching cores, parity of closed shores, 2/3-cut gluing, and index-four/five snarks did not identify a universal ASC result. The present task is a same-cover constraint, distinct from the ordinary BF, FR and 5-CDC statements and their known reductions. This bounded literature screen is not an absolute priority claim or a claim of logical independence.

## Exact parity comparator
The standard T-join criterion is that each connected component of a graph contain an even number of prescribed odd-degree vertices; it is obtained by pairing them within components and taking symmetric differences of paths. See e.g. [Ulyanov, Hexagon 2612.04261v1, Lemma 2.3](https://hexagonmath.org/pdf/2612.04261v1#page=5). Applying this to D1 and the odd-degree vertices of D0 gives exactly the parity-fill criterion: every D1-closed shore crosses an even number of D0 edges. The underlying T-join theorem is standard, not novel. In a 3-matching core of an FR triple, D0 and D2 alternate on even circuits (Steffen, [arXiv:1209.4510v3](https://arxiv.org/html/1209.4510v3), §§2–3); their cut parities therefore agree. Every vertex in D1 has degree one or three, however, so every D1-closed shore automatically has even cardinality, irrespective of the fill criterion. The correct equivalent even count is the number of seam vertices in the shore, not its total cardinality. D0 has degree one precisely at seam vertices, proving its cut parity equals that count.

## Reductions and index-four completion
[Máčajová–Mazzuoccolo, Proc. AMS 2020](https://doi.org/10.1090/proc/15057) reduces the universal ordinary BF conjecture to cyclically 5-edge-connected snarks via cut arguments. That does not automatically give ASC on the same witnesses. For a 2-edge-cut, each perfect matching uses both cut edges or neither; the two shore replacement edges therefore have the same two matching labels after alignment. For compatible ASC witnesses one must also align front-triple multiplicity and parity-fill membership on the replacement edge. If front multiplicity is one, its fill bit may be forced by a D1 bridge. A 3-cut is met oddly, and in a BF cover the aggregate six crossing occurrences force each matching to use exactly one cut edge. Hence matching-label pairs on the three ports can be aligned, but exact front-label and parity-fill compatibility must still be established; ordinary cover gluing alone proves neither. No published unconditional ASC cut-gluing reduction found.

[Steffen 2015, Theorem 3.1](https://arxiv.org/html/1209.4510v3#S3) proves four perfect matchings covering E yield a 5-CDC by taking four even subgraphs formed as symmetric differences with the doubled perfect matching, plus the singly-covered 2-factor. The four-cover multiplicities at each cubic vertex are (2,1,1). Extending these exact four rows by two further matchings to a BF double cover requires those two new matchings to partition the singly-covered 2-factor, possible iff its circuits all have even length. Indeed such a completion implies a proper 3-edge-coloring (doubled perfect matching together with the two added matchings). Therefore a four-cover on any non-3-edge-colorable cubic graph cannot be completed by appending just two rows; this does not refute the existence of some *different* BF or ASC witness on that graph. When the completion exists, its first three original rows extend: the singly-covered 2-factor itself contains D0 and avoids D2, giving the parity fill. The graph-level implication π≤4⇒ASC is separate from the classical unconditional 5-CDC implication π≤4⇒5-CDC.

## Index-five availability and exact stress families
[Brinkmann–Goedgebeur–Hägglund–Markström, Generation and properties of snarks](https://arxiv.org/abs/1206.6690) enumerated cyclically 4-edge-connected snarks of girth at least five through order36. [Máčajová–Škoviera, STACS2022](https://drops.dagstuhl.de/storage/00lipics/lipics-vol219-stacs2022/LIPIcs.STACS.2022.56/LIPIcs.STACS.2022.56.pdf) explicitly records their 64,326,024-graph census and only two graphs not covered by four matchings: Petersen10 and windmill34. Thus authentic cyclically 4-edge-connected girth≥5 index5 snarks at orders22,26,28,30,36 are absent in that census; do not fabricate such benchmarks. Generic cubic multigraphs are different: digon insertion on the Petersen graph preserves the obstruction to a four-cover by projecting each perfect matching to the original edge iff both terminals used. Its six-cover extends by assigning the four matchings excluding the old edge to the two internal parallel edges in pairs; hence there is a five-cover, and exact index5 examples occur at every even order≥10 by iteration. These have 2-cuts and are not cyclically 4-edge-connected girth5 examples.
[Esperet–Mazzuoccolo 2014](https://arxiv.org/abs/1301.6926), DOI 10.1002/jgt.21778, provides the windmill infinite family requiring ≥5 matchings and NP-completeness of deciding π≤4. [Máčajová–Škoviera 2021](https://arxiv.org/abs/2008.01398) Fig.1 provides 34- and 46-vertex examples and the tetrahedral-flow characterization of four-coverability; [arXiv:2008.04775](https://arxiv.org/abs/2008.04775) separates matching index from circular flow number. Their [STACS2022](https://doi.org/10.4230/LIPIcs.STACS.2022.56) strengthens NP-completeness to nontrivial snarks. [Máčajová–Mazzuoccolo–Mkrtchyan–Zerafa 2020](https://arxiv.org/abs/2004.14049) refines the family of graphs requiring ≥5 matchings by matching/2-factor augmentations to class-I graphs. [Hägglund 2016](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i2p6/pdf) discusses oddness/resistance and the 34-vertex matching-index obstruction. [Karabáš et al., arXiv:2106.12205](https://arxiv.org/abs/2106.12205) constructs cyclically 5-edge-connected oddness-two snarks with arbitrarily high colouring defect, which is not an index-five theorem. [Goedgebeur–Máčajová–Škoviera, arXiv:1712.07867](https://arxiv.org/abs/1712.07867) smallest cyclically 4-connected oddness-four graphs have order44, again an oddness rather than index statement. The exact index must be verified independently for every supplied graph, especially orders38/42/44/46/50+ and cyclically 5-edge-connected tests. A BF witness implies π≤5, while no-four-cover certificates imply π≥5; having large oddness alone proves neither.

## Current status
The preceding Round XCIII primary-source firewall remains relevant: [Goedgebeur et al., 2608.10028v4 §5.5](https://arxiv.org/html/2608.10028v4#S5) separately verifies BF and 5-CDC for the five original PCC-negative graphs (all index4); [Zerafa 2609.28118](https://arxiv.org/abs/2609.28118) FR for claw-free graphs; [Ulyanov Hexagon 2612.04263v1](https://hexagonmath.org/2612.04263v1) oriented 5-CDC extending each optimal hexagonal core in defect-three snarks, but no specified simultaneous BF and second-member seam intersection. None proves the exact ASC law or its same-cover gluing. The computational and kernel evidence in this round must decide the narrower assertions on their own merits.

## Further checks and scope corrections

* [Esperet–Mazzuoccolo, §3 and §5](https://arxiv.org/pdf/1301.6926)
  use the windmill construction. Theorem 6 propagates the lower bound
  on index, Lemma 7 propagates BF, and Corollary 8 concerns the recursive
  family starting with Petersen. For mixed seeds or the 46-vertex seed
  use Theorem 6 and the explicit BF upper certificate, not membership in
  that narrower recursive family. Section 5, problem 2, explicitly asks
  whether a cyclically five-edge-connected snark other than Petersen can
  require five matchings. I did not identify a certified high-oddness
  example satisfying both restrictions in the sources checked. This
  is a limit on test coverage, not a nonexistence assertion.
* [Abreu–Kaiser–Labbate–Mazzuoccolo, Treelike Snarks](https://doi.org/10.37236/6008)
  ([preprint, §§3 and 5](https://arxiv.org/pdf/1601.00870)) is the source
  for the ordered Petersen fragment, binary sum and reversed fusion used
  here. Theorem 5.1 supplies the lower bound five. The 216-state ASC
  certificate in this round concerns a specific simultaneous labeling;
  prior excessive-index or BF results alone do not supply that labeling.
  The family attribution follows the paper's author list.
* The [Lukot’ka–Máčajová–Mazák–Škoviera construction, §8](https://arxiv.org/pdf/1212.3641)
  supplies the Steffen-pole control already used in Round XCIII. Its
  particular six-copy wiring has large oddness and cyclic connectivity
  five, but the present explicit four-cover excludes index five.
* The two-cut proof in this round does not glue arbitrary solutions of
  the two ordinary caps. It changes the smaller graph so that the two
  stars to be restored see one common three-cut. The three-cut result
  itself is an exact compatibility criterion, not universal independent
  permutability. No transfer of a classical minimal-counterexample
  theorem to the coupled law is assumed.
