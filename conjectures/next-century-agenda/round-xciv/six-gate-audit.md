Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# XCIV · Six gates and computational certificates

## 1. Adversarial tests

Run from the repository root with Python 3.11+ and assertions enabled:

    python3 conjectures/next-century-agenda/round-xciv/replay.py

This standard-library verifier imports the hash-pinned XCIII replay and
its earlier graph data. No downloaded graph files, random timeouts or
solver services are needed. Integer masks use the listed/sorted edge
order, preserving occurrence IDs. The checksum target is the **default**
run. Add `--full` for the large exhaustive histograms below. That option
can take much longer and uses more memory. Its output differs by design.

### Exact BF distributions

The columns are the numbers of unordered BF row multisets having the
indicated number of feasible designations. Complementary triples pair up.
For each multiset the script checks exact double coverage, computes the
ten triples containing row zero, and doubles the successes. It tests
parity after unioning **all** D₁ edges. This is not an isomorphism count.

| Input | BF | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Flower J7 |13776|0|0|0|0|728|1512|6384|784|1176|0|3192|
| Double-Star |7484|0|0|180|560|1060|2300|1740|560|740|40|304|
| Index-5 Fig. 1, 34 |7392|296|584|672|968|2016|1128|336|14|96|192|312|
| Goldberg 5 † |541020|1708|10320|39825|80515|116235|115342|81350|40860|34410|10100|10355|
| Girth 6, 36 #1 † |1387072|0|792|6408|49392|229104|335052|438204|69012|61812|0|197296|
| Girth 6, 38 #1 † |246760|120|1940|11508|32052|49132|57340|51628|24876|10804|1144|6216|
| Index-5 Fig. 1, 46 † |397440|16976|62832|66048|87488|65872|25328|20720|28816|5952|6912|10496|

The girth-six order-28 and order-30 controls return the J7 and Double-Star
distributions respectively; they are not counted as independent evidence.
† Full counts from exhaustive development enumeration (including a
separate compiled implementation); the optional pure Python path recomputes
and asserts the complete histograms. The default verifies a 3,000-cover
prefix for each daggered input plus specific blocked covers at 38, 40 and
46 vertices. **Never infer zero blockage from a clean prefix:** Goldberg
5 has no blocked cover in that prefix. Enumeration branches on an uncovered
edge and adds exactly its residual row demand, permitting repeats; choosing
a deterministic edge and all missing rows at once avoids order overcounting.
A final row or pair is forced by residual masks or a disjoint split.
The full loop checks sorted-multiset uniqueness.

### Index and resistance

* A minimum-index search branches on an uncovered edge, tries every matching
  covering it, and memoizes the remaining problem. It rules out four and
  supplies five on P₁₀ and the order-34 and order-46 Fig. 1 snarks.
  The 21 base/digon records reach 10,22,26,28,30,34,36,38,42,44,46,50,54.
  In a digon insertion each matching uses both external links or neither,
  so contracting projects every cover. The lifted five-cover and BF rows
  give upper certificates. The new examples have two-cuts.
* Windmill tests include orders 34,58,106,142,178,322,430. Use the source
  lower bound and direct six-row upper witnesses, not an index search over
  hundreds of vertices. Deleting edge-zero endpoints in the 34/46 seeds
  leaves an internally uncolorable pole (exhaustive three-color search).
  Three retained disjoint poles imply oddness at least four, five imply at
  least six and nine imply at least ten. Indeed, deleting one vertex from
  each odd cycle of any 2-factor leaves a Tait-colorable subgraph, so at
  least one deletion is necessary per pole. The 322- and 430-vertex tests
  delete only connector endpoints in the second stage. Each exhibited
  BF cover there passes **2/20**; that is not a maximum over covers.
  Fundamental tree cuts form a binary cut basis, and a cut of size ≤3
  crosses at most three tree edges. The exact small-cut histogram consists
  only of the singleton cuts. The lower bound five for these windmills
  uses [Theorem 6](https://arxiv.org/pdf/1301.6926), not Lean.
* The order-150 cyclically-five-connected control passes but has **index
  four**: the four displayed matching masks on the 7-pole lift identically
  across its six copies, and internal uncolorability rules out three.
  No verified simultaneous cyclic-five, high-oddness, index-five input
  was located. See the [source limits](firewall.md). No substitution of
  high oddness for high matching index is made.

### Open poles and full wiring sweeps

Remove the first deterministically selected path of k−2 vertices from
each of Celmins–Swart 1 and 2, Loupekine 1 and 2, Petersen and the order-34
index-five source. For each k test every permutation between each unordered
pair, including two copies of a single type. This exhausts the wirings of
these **specific poles**, not all pole extractions or all BF assignments.

| Ports | Wirings | No initial alignment | Still missing after switches | Directly rescued |
|---:|---:|---:|---:|---:|
|3|126|0|0|0|
|4|504|216|0|0|
|5|2520|2046|0|0|
|6|15120|13914|7|7|

A state retains the entire boundary bitmask of each of six rows, sorted
within the two halves, plus a fill mask. For a designation, D₀ bits are
forced and D₁ terminal bits enumerated. Internal completion is exactly the
even component-demand test. Equality after permuting ports supplies a
single alignment of both halves, hence a global witness. Initial pools
take at most 32 closed covers and add two blocked ones for CS1. Four
80-step walks (seeds 9400+100k+j, j=0..3) switch a connected part of
two rows' symmetric difference on the open pole. Each resulting pole
cover is rechecked. Remaining misses were two Petersen fragments: all
seven graphs have direct certificates from renewed matching search.
The log reports blocked open slices in the initial pool, not an intrinsic
invariant of the open pole.

### Correlated networks

For each fixed block cover the verifier enumerates all 720 row orders
and projects a spanning-forest fill and its fundamental-cycle differences
onto **all** ports simultaneously. This retains the full affine image.
Disjoint cap positions, joint labels and the actual reassembled topology
are checked. A cycle of port bundles need not give a separating cut at
each bundle. A negative here refers to the chosen closed-block witnesses
and gluing model only.

* A two-cut joining CS1 at edge 10 to CS1 at edge 15 has disjoint
  fixed profiles of sizes 18 and 6.
* All pairwise projections intersect in the reversed three-port ring
  (64 vertices) and reversed branch (90 vertices), but their full
  fixed-cover joins fail. The identity wirings work.
* Replacing **one** CS1 cover repairs each of the three negative joins
  on the identical topology. The reconstructed matching rows and parity
  bits are checked edge by edge. Other controls include chains, two-port
  rings and branches, and a mixed chain.

### An infinite-family argument outside Lean: the treelike fragments

Use the ordered fragment, sum and fusion in
[Abreu–Kaiser–Labbate–Mazzuoccolo §3](https://arxiv.org/pdf/1601.00870).
The following finite certificate and induction are **not kernel theorems**.

Encode a label by a seven-bit integer. The low six bits indicate exactly
two matching memberships; the high bit is the fill bit. A front weight
zero forces that bit on, two forces it off, one permits either. At a star
the XOR of the labels must equal 63. This condition suffices: each of
six positions must occur oddly and there are only six occurrences, so
each occurs once. The high bit has even parity.

Start with the following five boundary words in the paper's port order:

    (3,76,5,5,112)     (3,76,5,112,5)    (3,76,73,81,104)
    (3,88,3,97,6)      (3,88,88,76,112)

Close under permutations within halves and the simultaneous half swap
that toggles the high bit on the seam. These operations preserve the
star equations since every star has zero or two seam edges. The resulting
set U has 216 elements. The verifier `treelike94` constructs the actual
11-vertex Petersen fragment, searches the 14 internal labels for each
word, and prints and checks their exact values. Thus every member of U
is realizable at a leaf.

To combine words x and y, require (x₄,x₅) = (y₂,y₁) using one-based
indices. Use the word (x₁,x₂,m,y₄,y₅), where m is 63 XOR x₃ XOR y₃
and must be allowed. This joins two pairs of loose edges and puts the
remaining three labels at the new star. The replay checks that **each**
word in U has such a decomposition with both children in U. It need
not be true that every combination lands back in U. Induction on any
binary bracketing thus realizes every word of U. The first word and its
reverse belong to U, so reversed fusion is possible. This gives a BF
cover and fill for every graph in the cited recursive description.
Using the paper's Theorem 5.1 for the lower bound, these are index-five
graphs. The certificate does not cover arbitrary five-poles or arbitrary
snarks.

## 2. Native carrier

The only new module imports the frozen Phase 1 carrier and two targeted
linear algebra dependencies. Ports and interior edges use occurrence
subtypes; parallel edges are not identified. The first three matching
positions, six exact double-cover rows, evenness and the frozen rule
are unchanged. No standalone file is introduced.

## 3. Sharp fixed-witness failures

`cel94_cut_table`, `cel94_noExtend`, `cel94_hasASC` and
`cel94_connected` close the connected all-20 example. For a four-cover
completion the eight-vertex example changes **only** the front triple.
The J₅ and 52-vertex examples test retaining three and four supplied rows,
respectively. They do not rule out alternative choices on those graphs.

## 4. Structural reach

`parity_fill_iff_closed_shore` and `parity_fill_iff_component94`
identify the exact residual test; `seamLaw_reduced_iff94` eliminates
disconnected, small-cut and Class One cases from the universal target.
The triangle and three-cut results address genuine cap interfaces.
See the [proof outline](README.md). Phase 1's BF and five-row CDC
projections remain unchanged.

## 5. Scope

The [priority note](firewall.md) separates standard T-joins, ordinary BF
and classical four-cover implications from simultaneous extension.
Neither logical independence nor an unconditional graph-level
four-cover-to-ASC implication is claimed.

## 6. Kernel and replay

[Verification](verification.txt) records the default transcript. The Lean
kernel does not consume Python results. The previous 58-entry manifest is
reconstructed before the earlier baselines; no frozen module is changed.
The full optional enumeration is outside the default digest. No
universal existence verdict follows from any finite search.
