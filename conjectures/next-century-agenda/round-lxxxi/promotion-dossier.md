# TwoDefectNormalForm — minimal specification #4 and intrinsic proof dossier

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

## Status and exact statement

The independent referee accepted PR #84 and merged it into main at
6bc14d0b4c08f5689f3507f8494af34e98d511be, authorizing benchmark
promotion (not SSS+ Master-seat admission). This round implements
that decision without reinterpreting the Phase 1 candidate. The
universal proposition is still **Open***. The standalone 75-line
specification contains all twelve core definitions and one elementary
block-set accessor, no theorem. All mathematical proof work is in
the separate sanity module. Exact universes u,v are retained.

Fix a field K, K-module V, rank n, and n actual Mathlib bases
b_c : Fin n → V. The carrier is the finite equivalence permutation
on labels (c,j) ∈ Fin n × Fin n. Labels, not vector values, are
permuted into destination block slots (i,k); thus repeated vectors
and parallel directions do not identify source occurrences. A
state is valid exactly when its n blocks are linearly independent.
D(p)=∑_i(n−|colors in block i|). A rainbow state has exactly one
occurrence of each color per block. The two-block move can
repartition the complete union of two blocks and does not touch
the others. Both endpoints of every filtered edge must be valid
and satisfy the cap. The target is

    def TwoDefectNormalForm : Prop := RainbowNormalForm.{u,v} (fun _ => 2)

where the latter asks for a single valid rainbow root z for
every basis tuple, and an actual finite path from every valid
start p to z with each vertex at D≤D(p)+2. The frozen equivalent
proposition and new standalone target are definitionally equal
(standalone_twoDefectNormalForm_iff_frozen); the instance, general
slack and unbounded quadratic proposition are likewise Iff.rfl.
There is no hidden choice of different roots, fixed characteristic,
or post hoc slack.

## Three-phase evidence retained, not inflated

| Verified object | Precise scope |
|---|---|
| twoDefectNormalForm_implies_rota | Conditional exact RotaBasisConjecture, all fields and ranks |
| twoDefectNormalForm_implies_white_multiset_ge | Conditional arbitrary quadratic represented multiset-fiber connectivity, k≥r; not symmetric White |
| oneDefectNormalForm_refuted | Fixed +1 fails in rank 3 Latin example, over genuine bases |
| unrestrictedNormalForm_iff | With slack n², exactly RotaBasisConjecture AND SquareQuadraticConnectivity |
| latin_allRank_twoDefectNormalForm | Unconditional all ranks and fields for identical bases, no external JM graph assumption |
| latin_allRank_pair_path_counted | Cap max(D(P),D(Q),2), length ≤4n²+D(P)+D(Q)+2n |
| instanceNormalForm_failure_dichotomy | Exact positive-defect trapped basin OR two rainbow endpoints disconnected at cap 2 |
| peakRankFive_shortest_vs_bounded | Actual field-uniform D4 endpoints, unique shortest peak D7, longer cap4 path |
| rainbow_twoStep_zero_compress | Any two-step rainbow-to-rainbow path either already at zero or bypassable by a direct move |
| nonMatroid_saddle_three_barrier / nonMatroid_saddle_three_not_matroid | Exact saddle three on restricted nonmatroidal block system; explicit basis-exchange failure |

The [Phase 3 dossier](../round-lxxx/README.md) records 102 complete
rank-four represented graph instances (6,621,810 valid partitions)
and eight complete rank-five cap-two components (23,031,123 state
instances, 4,607,258,815 repeated valid pair inspections), plus
exact positive-defect shells, plateau paths, and a disclosed capped
larger F2 cap-four screen. These are finite falsification tests,
not universal proof or independent priority. Rank-three sharpness
does not by itself establish universal sufficiency of two.
Logical independence of the bounded law from the unbounded
conjunction was not proved; the 3≤k<r projection gap remains.

## Intrinsic projective and combinatorial invariances

The full graph, not merely whether a root exists, is invariant.
For a common ambient linear equivalence, every block family is
mapped through the same injective/surjective linear map. Its
linear independence is equivalent in both directions. A
per-occurrence unit scaling multiplies its coefficient in a
linear relation by that unit; the inverse unit restores the relation.
Thus all valid states coincide exactly, including over characteristic
two and for repeated source vectors. Every finite path at every
cap is literally the same relation under either change.

A source-label permutation is (c,j)↦(π(c),τ_c(j)); the new basis
tuple uses old vectors at those labels. Map an old packing p to
p followed by the inverse label map. Destination blocks and
their slots are untouched, so the two-block move iff is immediate
from injectivity. Color images are transported by π⁻¹, preserving
their cardinalities and rainbow bijectivity. Slot permutations
have π=identity, so even the source color sets stay unchanged.
A bijective transport of every filtered edge gives both directions
of finite path transport, and a chosen root itself maps bijectively.
The theorem reindexBases_commonRoot_iff works for *any* cap function
of the starting defect; the four requested InstanceNormalForm
equivalences are its exact specializations or identity-carrier
validity equivalents, not estimates with a changed allowance.

Moreover LabelIndependenceEquivalent compares the actual independent
finite subsets of labels for two potentially different fields and
ambient modules. packBlockIndexEquiv gives an exact finite bijection
from a block's slots to its label set, so block independence is
equivalent to independence indexed by that set. Hence the same
labelled matroid gives equal validity predicates in every state
and the same filtered graph. instanceNormalForm_labelIndependence
is representation invariance even when representations are not
projectively equivalent. The color partition is essential: this
does not assert invariance under arbitrary mixing of colors that
changes the input basis partition. Nor does it claim that the four
displayed geometric operations characterize all representations
of an isomorphic matroid.

## Coordinate-free complete flag theorem

HasCommonCompleteFlag b is defined in the audited sanity module
using actual Mathlib submodules of V, not assumed coordinate
vectors. There exist a chain F : Fin (n+1) → Submodule K V and
one permutation e_c per color such that

- F(0)=0, F is monotone, and dim_K F(k)=k;
- b_c(e_c(j)) lies in F(j+1) but not in F(j).

For positive n choose any color c₀, and let ref consist of its
adapted basis vectors in that order. Each first k tuple of ref
lies in F(k); it is linearly independent of cardinality k.
The span therefore has dimension k, is contained in F(k), and
is equal to F(k). This is flag_prefix_span. In reference-basis
coordinates, membership in F(k) forces coordinates i≥k to zero
(flag_repr_zero). If an adapted vector's pivot j vanished along
with all higher coordinates, its basis expansion would lie in
F(j), contradicting nonmembership (flag_repr_pivot). Consequently
the exact coordinate basis tuple obtained by independently
reindexing each color, then using ref.equivFun, satisfies frozen
CommonFlagAligned. The underlying theorem intrinsicAligned_coordinates
proves the pivot and support claims, rather than appealing to a
general triangular-matrix slogan.

Invoke the frozen unconditional Phase 3 aligned-family theorem
with cap max(D,2). The new ambient-map and source-relabel path
equivalences transfer that very root and all its paths to the
original tuple, preserving cap and validity. The n=0 case is
handled directly by the unique packing and vacuity of all blocks;
no reference color or extraneous finite-dimensional assumption
is needed for an empty basis tuple. In positive rank, finite
dimension follows from the actual reference basis.

Precisely:

    intrinsicCompleteFlag_common_root_max:
      HasCommonCompleteFlag b →
      ∃ z, packValid b z ∧ packRainbow z ∧
        ∀ p, packValid b p →
          Relation.ReflTransGen (defectStep b (max (packDefect p) 2)) p z

    intrinsicCompleteFlag_twoDefectNormalForm:
      HasCommonCompleteFlag b → InstanceNormalForm b

These are ordinary kernel-verified theorems for every field,
every rank and ambient space in the stated class, not an
unconditional proof of the full conjecture.

### Strict generality in the fixed presentation

The converse commonFlagAligned_implies_intrinsic constructs
the coordinate prefix submodule by the literal equations
v_i=0 for i≥k. It proves monotonicity, F(0)=0 and its exact
dimension k using an explicit linear equivalence with Fin k→K
(restrict to the prefix, inverse by zero extension). A nonzero
pivot proves nonmembership at the previous stage. No extra
coordinate-polynomial or characteristic hypothesis enters.

The shear E(x₀,x₁)=(x₀,x₁+x₀) is a linear equivalence over
every field, inverse E⁻¹(y₀,y₁)=(y₀,y₁−y₀). Start from the
frozen non-identical aligned pair of bases (e₀,e₀+e₁) and
(e₀,e₁). Map both through E and reverse the slots of the
second basis. The intrinsic flag is transported, with adapted
slot permutations; in particular its first line is spanned
by (1,1). The first vector of the first basis is (1,1), so
its coordinate at index 1 is 1≠0, immediately violating the
fixed coordinate-ordered CommonFlagAligned condition.
intrinsicFlag_witness_not_commonFlagAligned proves both
membership and failure in one statement uniformly in K.

The additional field-uniform flagWitness_nonaligned_lines and
flagWitness_not_rescaled_reordered_identical show that the
original two bases do not even have the same projective
direction set: no common linear equivalence, independent slot
permutations and unit scalings make them identical. The new
intrinsic theorem thus is not restricted to projectively
identical bases. It is, however, the orbit-saturation of the
coordinate-flag subclass under these allowed transformations
(in positive rank), not a claim of a fundamentally larger
class modulo those symmetries.

## Registration and reproducibility

This is approved Original benchmark specification #4 alongside
the frozen 185-line core, 116-line QuantumPCP and 67-line
OptimalProofSystem. The new pure specification is independent
of all Campaign modules; every proof dependency sits in the
separate sanity module. The audit enforces physical line count,
targeted public Mathlib imports, literal required names,
no proof declarations, all frozen hashes, complete SHA256SUMS
coverage and the three-axiom whitelist. The local and fresh
clone replay procedure is documented in verification.txt.
Only the root overlay and package register change; historical
Master/Selected/Reserve rows and the entire archive remain
verbatim. No new Master seat or external upstream PR.
