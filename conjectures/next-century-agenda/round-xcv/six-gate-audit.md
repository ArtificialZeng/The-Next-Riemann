Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCV | Six-gate audit

Run `python3 conjectures/next-century-agenda/round-xcv/replay.py` from the checkout, Python 3.11+ with assertions enabled. No solver, third-party package or download is needed. Preserve the previous dossiers: the verifier hashes and loads XCIV's harness, including the frozen graph data it consumes. Seeds and budgets are literal in the script. The topology ordering is significant, particularly for certificates containing parallel edge occurrences. The [transcript](verification.txt) includes the full replay.

## 1. Can one capped vertex omit a required state?

No omission on these inputs. For each cover and designation, require the D0 edges, forbid D2, and solve the remaining mod-two degree equations on D1. A spanning forest eliminates demands from the leaves. An odd residual root rules this designation out. Fundamental cycles generate the homogeneous solutions; project their span **jointly** on the three ports. The complementary triple toggles precisely the seam. Every retained state is checked against six perfect matchings, double coverage, forced fill bits and even vertex degrees.

| Input (distinct edge lists) | Number | Vertices tested |
|---|---:|---:|
| Petersen, Blanuša 1 and 2 (dot2, dot3) | 3 | 46 |
| Flowers J5/J7, Loupekine 1/2 | 4 | 92 |
| Celmins–Swart 1/2, Double-Star, Goldberg 5 | 4 | 122 |
| Two index-five examples (34 and 46) | 2 | 80 |
| Both order-52 counterexamples | 2 | 104 |
| Girth-six records at 36 and 38 | 2 | 74 |
| Total | 17 | 518 |

All **3,626/3,626** vertex/key pairs have witnesses. This settles the exact support, not the number or proportion of realizing covers. The log's `exhaustive False` means the cover iterator was not drained after all seven possible keys had been found. No negative answer is inferred from a capped search. Bits are little-endian: fill masks 0,6,5,3 give keys 0–3 in profile 111. In profile 210 the key is four plus the singleton's position.

All 859,488 vertex pairs with wiring (unordered input types with repetition, all vertex choices, all six bijections) admit all seven compatible keys. As an independent reconstruction, 153 input-type pairs × six orders × seven keys = 6,426 actual sums at vertex zero were rebuilt, with the two shores aligned and the complete matching and parity data rechecked. This tests **one** interface at a time.

## 2. Where does actual boundary rigidity begin?

For the listed samples remove a fixed adjacent pair (four ports) or an induced three-vertex path (five ports). On the remaining vertices a loose edge covers only its retained endpoint. Enumerate open perfect matchings recursively, then all unordered six-row multisets with exact edge multiplicity two, including repeats. For each triple and fill boundary the component parity test is exact. Sort the three row masks within each half, **not** the port coordinates; do not quotient by half swap here. Necessary row parity, port multiplicities, fill parity and D0/D2 constraints give ambient alphabets of 262 and 3,870. These are upper bounds, not asserted universal realizability sets.

| Selected pole source | Four-port BF multisets | Keys | Five-port BF multisets | Keys |
|---|---:|---:|---:|---:|
| Petersen | 9 | 138 | 26 | 1,254 |
| dot2 | 113 | 242 | 375 | 2,290 |
| dot3 | 116 | 246 | 340 | 2,238 |
| Loupekine 1 | 588 | 262 | 2,787 | 3,488 |
| Loupekine 2 | 592 | 262 | 2,594 | 3,764 |
| Celmins–Swart 1 | 2,414 | 244 | 5,830 | 3,254 |
| Celmins–Swart 2 | 2,510 | 256 | 8,207 | 3,754 |

All fourteen enumerations reached exhaustion. The omissions are genuine for the selected holes, but **none** gives a disjoint pair: 28 pairs with repetition × (24 + 120) = 4,032 successful wirings.

For nine larger sources (index-five 34/46, Goldberg 5, girth-six 38, both G52, both Putman 112, Z150), take 24 closed covers along a switch walk, then open switches, including exchanges starting at a loose edge on the five-poles. These are **lower** bounds on support. Nevertheless the explicit subsets already intersect after every permutation for the remaining 108 pairs: 2,592 four-port and 12,960 five-port wirings. Across all sixteen source types this proves compatibility in **19,584/19,584** tested wirings. It does not calculate full spectra on those nine large sources, or on every possible hole.

## 3. Can correlated ports block all covers?

Each block retains a single joint profile across its holes. For a fixed capped cover the search projects all 20 designations and 720 row orders with the possible fills. It propagates support across seams, then branches on a smallest unresolved domain. `CAPPED` is not failure. `UNSAT FIXED` excludes these capped block choices only; `UNSAT POOL` excludes only the supplied finite domains. A global assignment need not extend through the removed caps.

Nine skeletons, each with identity and reverse connections, give 18 networks with 3, 4, 6 or 8 blocks and orders 94–524. Nine pass immediately. In the 150-vertex identity ring, every neighboring pair passes locally yet the joint search fails for the initial covers. Four of the nine misses are repaired by changing capped covers. The other five have explicit seven-bit certificates for their **original** edge lists: the 150 identity ring and both wirings of the 470 and 516 rings. Rewired successes are logged separately and do not count as original repairs.

Four of those certificates were found by switching on the open pieces. The reversed 516-vertex certificate was found offline with a localized mixed-integer search (SciPy/HiGHS). Its validity does not depend on that solver: the script checks the ordered edge digest, cubic stars, connectivity after every edge deletion, both halves, and fill. Relative to the identity certificate, 94 of 774 edge masks change, 273 bits in total; each changed edge has an endpoint within distance four of a seam endpoint. This is not a minimum-radius assertion.

## 4. High oddness, cyclic connectivity and the four-matching boundary

* In a tree of two-edge joins each perfect matching uses both or neither crossing edges. Capping gives local perfect matchings. Sewing can destroy at most two odd complement cycles per join. All six odd44 chain inputs have exact minimum four by matching enumeration; the resulting 264-vertex chains therefore have oddness at least 24 − 10 = 14. No such inference is made on a ring with correlated holes.
* Every cut of size at most four is an XOR of at most four fundamental cuts of a fixed spanning tree. Both sides are checked for cycles. J5, J7, J9, J11, J13, Double-Star and a girth-six 28-vertex record pass cyclic-five. Szekeres, Watkins, both Celmins–Swart and the selected 38-vertex record exhibit cyclic four-cuts. They remain stress tests but **not** cyclic-five evidence.
* The Lukot’ka tests substitute a punctured Petersen at every vertex of six skeletons in three port orders (18 networks up to order 468). Three chains of edge-deleted Petersen blocks between two hubs give five additional orders 32, 62, 152, 302 and 512. Every result is rechecked edge by edge.
* On G52 and its switch, odd44-1 through -31, girth-six 36/38, both Celmins–Swart, both Loupekine and Goldberg 5, complete PM lists give a four-cover witness. Both Putman graphs and Z150 have direct four-cover certificates. All 43 inputs have separate ASC witnesses. This neither completes arbitrary four-covers nor proves that index at most four implies ASC.

## 5. Kernel and comparator boundary

The [proof guide](README.md) separates the seven-key theorem from empirical saturation. The script checks the 216 labelled treelike states independently; Lean uses five representatives with explicit derivations, not a trusted state table. Infinite W-chain separation and the general five-row bridge are Lean theorems. Ordinary CDC, ordinary five-covers on special families and T-join techniques receive no independent novelty credit. See the [source audit](firewall.md).

## 6. Decision

**Outcome B** for the unchanged law. No graph-level obstruction surfaced. The verified finite omissions at higher port counts make a natural next target: find a forced simultaneous incompatibility across all covers of a cyclic network, not just a collection of incompatible preferred witnesses. The result is for referee review, not automatic admission.
