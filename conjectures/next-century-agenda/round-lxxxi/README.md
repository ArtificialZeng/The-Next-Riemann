# Round LXXXI — standalone TwoDefectNormalForm benchmark promotion

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Approved for Post-gln Minimal Lean 4 Century Challenge Specification
#4 — Original, Open*, 3-Phase Crucible Verified.** This implements the
referee's promotion decision following the independent arm64 replay of
Round LXXX (PR #84, release
[v2.9.0-two-defect-rainbow-phase3](https://github.com/ArtificialZeng/The-Next-Riemann/releases/tag/v2.9.0-two-defect-rainbow-phase3)).
It is not a proof of the universal conjecture, not a claim of absolute
priority, and NOT unilateral SSS+ Master-seat admission. The eleven
historical M1–M11 seats, S1–S20, R1–R17, and all archival material are
unchanged. The only root README edit is its Post-gln status overlay.

## Package and exact status

- [TwoDefectNormalForm.lean](../../../lean4_challenge/NextRiemannChallenge/TwoDefectNormalForm.lean):
  75 physical lines, including author metadata, comments and imports,
  within the 85-line ceiling. Exactly three targeted public Mathlib
  imports, no project import or proof declaration.
- [TwoDefectNormalFormSanity.lean](../../../lean4_challenge/NextRiemannChallenge/TwoDefectNormalFormSanity.lean):
  106 named kernel-audited theorem declarations covering definitional
  equality to the frozen target, its flagship projections/calibrations,
  exact graph and representation invariance, and a coordinate-free
  common complete flag theorem.
- [Promotion dossier](promotion-dossier.md): mathematical statement,
  exact proof dependencies and limitations; [firewall](firewall.md):
  cutoff 31 December 2026 source review; [verification](verification.txt):
  pinned build/kernel/manifest and clone replay transcript.

The exact constant-two target quantifies universally over the field,
ambient module and square tuple of bases; a single rainbow root must
be reachable from **every** valid start p at maximum defect D(p)+2.
All intermediate states have actual independent blocks. It retains
the labeled occurrence permutation carrier (including repeated vector
values) and arbitrary two-block repartitions, not only swaps of one
element. The standalone/frozen equivalence theorems are Iff.rfl;
the syntax is genuinely definitionally identical. This is not a
different strengthened or weakened candidate.

## Geometric closure

The common linear map, independent nonzero occurrence scalings,
color relabeling and per-input-basis reindexing are all exact
equivalences of valid states and filtered path relations.
A further theorem compares arbitrary representations of the same
independent label subsets, even over different fields. For an
intrinsic common complete flag the original basis tuple has a
common rainbow root with the stronger cap max(D(p),2), in its original
coordinates and slot order. The field-uniform sheared reordered
rank-two witness satisfies the flag property but fails the frozen
coordinate-ordered hypothesis. See the detailed dossier for the
rank-zero case, dimension proof and orbit-saturation boundary.

## Verification

Use the pinned Lean 4.37.1 / Mathlib 4.37.1 package and run:

    lake build
    python3 audit_spec.py --kernel
    sha256sum -c SHA256SUMS

On macOS the last command may be replaced by
shasum -a 256 -c SHA256SUMS. The static audit locks every one of
34 inherited proof/specification modules, enforces the standalone
line cap and import/declaration constraints, checks the required
theorem names, and verifies complete manifest and kernel coverage.
The only lint directive specific to the new specification is scoped
to the declaration whose exact requested namespace and name repeat
TwoDefectNormalForm; it changes no proof or definition semantics.
All previous module hashes, dependency pins, license, aggregator,
and 1,175 inherited conjecture files remain intact.
