Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# XCIII · Evidence by gate

## 1. Adversarial search — bounded survival

Run `python3 conjectures/next-century-agenda/round-xciii/replay.py` from the
repository root (standard library, Python 3.11+, assertions enabled).
The first frozen graph-data block of [Round LXXXIV](../round-lxxxiv/six-gate-audit.md)
is hash-checked and loads the earlier audited graph sources. No network,
solver or timing-dependent choice is needed. The replay checks certificates
rather than requiring a repeat of the discovery search. It does not import
the truth of any earlier candidate.

### Exhaustive small inputs

The generator takes the least unfinished vertex and distributes its
remaining incidences to higher labels as a multiset, decrementing residual
degrees. This enumerates each labelled loopless multiplicity matrix once,
including disconnected graphs, parallel bundles and digons. Deleting an
edge occurrence must leave its endpoints joined. The empty graph is
vacuous and odd orders are impossible. Two disjoint perfect matchings
together with the remainder provide a checked Tait partition, hence a
witness even with avoidance.

| Vertices | Generated | Bridgeless and witnessed |
|---:|---:|---:|
| 2 | 1 | 1 |
| 4 | 10 | 10 |
| 6 | 760 | 670 |
| 8 | 190050 | 157290 |
| Total | 190821 | 157971 |

### Exhaustive fixed-cover tests, not just positive samples

Enumerate all perfect matchings, then solve the exact edge demands of two,
allowing repetitions. Branch on a deficit edge and insert **all** rows
still needed there as an unordered multiset. A newly saturated edge
excludes all future rows using it. The last one or two rows may be forced
by set subtraction. Check uniqueness of sorted row multisets. For every
one of the 20 front index sets test parity by D₁ components and independently
check residual Klein-flow feasibility: force a sole unassigned incident
edge by XOR, reject zero or inconsistent values and branch exhaustively
on the three nonzero values otherwise (fix the first by symmetry).

| Source | PMs | BF multisets | Slices failing parity | Slices passing | All-20 failures |
|---|---:|---:|---:|---:|---:|
| Petersen | 6 | 1 | 0 | 20 | 0 |
| Blanuša 2 (dot2) | 19 | 22 | 128 | 312 | 0 |
| Blanuša 1 (dot3) | 20 | 24 | 152 | 328 | 0 |
| Flower J5 | 32 | 132 | 560 | 2080 | 0 |
| Loupekine 1 | 36 | 161 | 966 | 2254 | 0 |
| Loupekine 2 | 36 | 161 | 932 | 2288 | 0 |
| Celmins–Swart 1 | 56 | 466 | 4272 | 5048 | 2 |
| Celmins–Swart 2 | 59 | 500 | 4660 | 5340 | 0 |
| Total | | 1467 | 11670 | 17670 | 2 |

All 29,340 residual flows exist. The two failed unordered covers on the
connected 26-vertex graph are logged by sorted perfect-matching mask
indices. They are **not** failed graphs. Only the separate 20-copy example
is claimed here as a kernel proof of all-orderings failure.

### Larger attacks

The 80 named certificate records are not 80 isomorphism classes. They
include the two source 52s, both 112s, the 68-vertex example, switched and
unswitched W chains at 60/68/76, both Blanuša, Loupekine and Celmins–Swart
graphs, Flower J5/J7/J9, Double-Star, Goldberg 5 and 7, Watkins, Szekeres,
girth-six examples at 28/30/36/38, the 31 order-44 oddness-four source
graphs, index-five controls, digons, 2- and 3-sums, dot products, rings
and substitutions into K₄ and Petersen. See [LXXXII](../round-lxxxii/six-gate-audit.md),
[LXXXIII](../round-lxxxiii/six-gate-audit.md) and LXXXIV for the edge-list,
graph6 and multipole provenance. Index-five and oddness-four are distinct:
the two index-five controls have oddness two. Avoid witnessed=False means
no positive certificate is supplied, **not** a negative decision.

Discovery used exact three-bit domains, enforcing XOR zero on each star,
branching on smallest domains and changing cover/triple after a timeout
(2,000 nodes per designation in the supplied search routine). Cover
switches exchange two rows along an alternating component, seed 9301+n.
Both Putman cases have direct certificates after switching (tags 3 and
42); no capped search is used as a negative result. Verification checks
six perfect matchings, occurrence multiplicities, the designated indices,
all three evenness equations, the exact rule and any claimed avoidance.
All 1,024 subsets of Petersen vertices are independently replayed for
triangle expansion, including G22 and T(P₁₀). Put the external label and
matching pair on the opposite triangle edge; each new vertex sees the
original three labels. Both full 156-vertex expansions of the 52s pass too.

**High oddness.** In addition to the order-46 digon control (only a
two-cut), subdivide edge indices 2 and 25 of sorted odd44-1 and join the
new vertices. All 816 perfect matchings leave four odd circuits each.
All cuts up to size three are singleton stars. For a cyclically
5-edge-connected test with oddness at least six, use six copies of the
25-vertex 7-pole construction of [Lukot’ka et al., §8](https://arxiv.org/pdf/1212.3641).
The script specifies the wiring, rules out even a proper three-edge
coloring of each pole's internal edges, and independently checks a lifted
ASC certificate. Each spanning 2-factor must have an odd circuit meeting
each uncolorable block in the following precise sense: deleting one vertex
per odd circuit leaves a 3-edge-colorable subgraph (alternate two colors
on the surviving cycles and paths, third on matching edges). At least
one deletion is needed **in each disjoint block**, hence at least six
odd circuits, not necessarily internal circuits. To check connectivity,
a cut is determined by the tree edges it crosses. XOR all combinations
of one to four fundamental cuts; the only cuts of size ≤4 are 150 vertex
stars and 225 adjacent pairs, accounting for the entire histogram.
These two constructed examples are not asserted to be catalogue entries.

## 2. Native statement

`SeamLaw` quantifies over finite occurrence-indexed cubic multigraphs.
`AlternatingSeamCover` chooses just M and C. Finsets give the exact
Boolean membership functions. The three allowed (a,b) cases are
(2,0), (0,1), (1,1 or 2); no orientation, girth or connectivity restriction
is added. `alternating_seam_iso` and `alternating_seam_disjoint` preserve
the predicate under incidence isomorphism and factor it over disjoint sums.

## 3. Sharpness

`classOne_empty_tail` gives two empty final rows. P₁₀ has the displayed
three-row witness but neither two rows nor three with single hits forced
on D₁. In either lowering, even incidences force D₂ together with the
twice-hit edges to be a perfect matching avoiding D₀. The exhaustive
Petersen matching lemma and a 6⁴ table rule this out. This concerns
these precise changes, not every variant of the conjecture.

## 4. Projections and obstruction

`asc_berge`, `asc_fan`, `asc_five`, `seam_alternates` and
`edge_completion` give the required maps. The last three matchings
already give the Klein flow. The exact additional binary condition and
its proof are in the [main note](README.md). No implication to a new
flow conjecture is claimed.

## 5. Separation and priority

`avoid_iff_petersen` and `avoidance_strict` dispose of the diagonal
strengthening. `cdc_unpairable93`, `bad93_no_parity_fill`,
`copies93_noExtend` and `copies93_hasASC` rule out arbitrary-witness
completion in either direction. They do not rule out a proof by
reselecting both witnesses. See [firewall](firewall.md).

## 6. Verification

The [verification transcript](verification.txt) covers native kernel
dependencies, exact file checks and deterministic replay. The Python
census is external evidence. No external search output is treated as
a Lean proof. Outcome B permits further testing, not promotion.
