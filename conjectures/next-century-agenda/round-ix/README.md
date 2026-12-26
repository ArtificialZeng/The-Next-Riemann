# Round IX — constructive correction and arithmetic direction duality

**27 December 2026 (UTC+08).** This edition does not preserve a conjecture after finding its refutation. It reports a constructive universal-fan upper bound derived from the audited 2026 KKT proof mechanism and withdraws NFCR. One new *exploratory* arithmetic candidate is retained on its own merits; no second flagship is manufactured and no SSS+ result is asserted.

[中文导读](README.zh.md) · [KKT proof audit, universal normal-fan construction, and rejection log](audit.md) · [Verification](verify.py) · [Results](verification.txt) · [SHA-256](SHA256SUMS)

## 1. A decisive negative result on NFCR

The KKT Theorem 5.1 integral-case control circuit, unlike its optimization-answer circuit, is independent of the polytope at fixed dimension and bit bound. Take the common polytopal linearity refinement of the polynomial number of universal control wires by a Minkowski sum of their positive support-function representations. On each open cone the scales and all decoded queries are fixed up to the homogeneous scale; the exact integer query *points* are constant. Thus all support functions of bounded-integer polytopes are linear on the common cone. This gives a compact polynomial-extension-complexity host simultaneously refining **every 0/1 polytope's normal fan** in dimension d.

Therefore, conditional on the audited KKT construction (no assumption P=NP), the universal signed subset-sum arrangement has polynomial refinement complexity, and so does the correlation fan. **NFCR is withdrawn.** The historical Round VIII body is retained with a prominent linked correction. Its curvature and fan-equivalence theorems are not withdrawn. The result pinpoints the information discarded by the host-only invariant: query answers and the cancellation partner remain potentially hard even when the common objective fan is cheap. The proof audit found no fatal gap in the integral conversion, independently reconstructed the cited short-vector decomposition using LLL, and spells out the remaining external-proof-status qualification.

## 2. New arithmetic exploratory target

| Priority | Origin | Potential | Exact conjecture / strict consequence |
|---:|---|---|---|
| 1 | **Original** (precise b-height / very-free curve law) | **S*/SSS*-track**, speculative; not admitted SSS+ | [Exceptional-Null Height–Curve Duality (EHCD)](birational-height-curve-duality.md): on every smooth projective geometrically rationally connected variety over a number field, some single finite extension realizes the closed very-free curve cone as the normalized generic arithmetic height-direction spectrum with all exceptional concentration removed. Strictly implies potential density for rationally connected varieties (the RC part of Campana's program), without dependence on a new conjectural theorem. |

The objects are the simultaneous exceptional-null b-height functional across smooth birational models and the compatible normalized very-free curve directions. They are functorial under the stated smooth morphisms, and the arithmetic spectrum is not artificially convexified. The full spectrum is proved for products of projective lines and split Hirzebruch surfaces, with all blowup tests, via rational map parameter spaces and very-free deformations. A generic plane sequence with positive normalized blowup exceptional height disproves the unqualified b-direction identity. The 16-point blowup gives a further **conditional** obstruction under the Vojta inequality to the earlier naive all-movable-cone guess, which is not retained.

Potential density alone does not state this directional/proximity equality over one field. But the central general equality is wholly open, the implication is to the rationally connected subproblem rather than full Campana/Hodge/Langlands, and the exact law needs independent priority review. We do not equate speculative new structure with recognized Millennium-level achievement.

## 3. Analytic corridor not nominated

The audit establishes a useful conditional Euclidean entropy–mass-gap rate identity from local OS cyclicity and an L² joint-density condition; exact free-field and rotor calibrations and a reversible product process falsify a stronger bounded-observable nuclearity implication. This does not force positivity of the Yang–Mills gap or independently establish the required continuum phase-space bound. Therefore no second speculative flagship is included.

All prior conjecture files are preserved except prominently marked NFCR corrections. The older 21-seat edition remains a dated snapshot. QLPE and CSSC remain separate speculative targets, neither promoted nor claimed proved. Passing finite exact checks is no substitute for the constructive audit or for solving EHCD.
