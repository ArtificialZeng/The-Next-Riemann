# Round XL — forty-round milestone and Campaign VI pre-flight

**Verdict: Continent A selected for substantive positive mathematics; no SSS+ nominee cleared all four gates.** Do not launch an unsupported three-round campaign or manufacture another Master seat. The new degree-filtered geometric cycle spectrum is an unranked research program, not a purported proof of Hodge or Tate. All ten Master seats are locked; AMCA remains the sole SSS+ architectural target. The positive results below are unconditional within their stated scopes.

[中文摘要](README.zh.md) · [Four-gate audit](selection-audit.md) · [40-round ledger](milestone-ledger.md) · [2027–2127 research map](century-map.md)

| Manuscript | Main results |
|---|---|
| [Exact CM cycle calibration](mixed-cycle-calibration.md) | For E:y²=x³−x, exact optimal effective-divisor generating degree on E²: 2 in characteristic zero and split primes, ceil(sqrt(p+1)) at inert p>3. Sharp lower bound by inseparable commutator; optimal effective curves from Hermitian positivity and isogeny factorization, including the semidefinite endpoint. |
| [Ordinary witness spectrum](ordinary-witness-spectrum.md) | Exact degree threshold from geometric order discriminant, polarized rational-isogeny counterexample (degrees 2 vs 4 despite identical compatible rational Hodge/étale/crystalline data), quantitative logarithmic lower bound for fixed non-CM reductions. |
| [General degree filtration](degree-filtration.md) | Fixed-budget specialization for all smooth projective arithmetic models outside finitely many primes; exact higher-codimension Künneth activation on E²×P^m; a bounded-residual algebraicity criterion, and strict proof why naive two-ended saturation is an equivalent concatenation of Hodge/Tate rather than an independent new law. |
| [Selection audit](selection-audit.md) | Primary-source 2025–26 verification including Dec 11 adelic comparison/period papers and Dec 19 Tate-divisor claim; B and C screened, A's independent dual-pillar gate not earned. |
| [Milestone](milestone-ledger.md), [Century map](century-map.md) | Ten-seat portfolio unchanged, forty-round summary, concrete future classification and three lethal attack vectors. |

## Principal exact new calibration

At p≡3 mod 4, every endomorphism α outside Q(i) has nonzero commutator [α,i] of zero differential, hence degree at least p. Rosati norm then forces deg α ≥(p+1)/4. All 2-torsion is rational, so (1+π)/2 is integral and attains that bound. The sharp projection-degree inequality for an effective curve C gives an actual optimal certificate of H-degree ceil(sqrt(p+1)). This is not only a rank-jump obstruction: optimal effective representatives are constructed, even when the corresponding Hermitian form is semidefinite. The two non-CM directions activate simultaneously at the optimum.

At ordinary primes the corresponding completion degree is ceil(2 sqrt(d(Δ))), with d(Δ)=(|Δ|+epsilon)/4 for discriminant Δ of the geometric endomorphism order. Thus compatible polarized rational realizations alone cannot recover effective witness costs. Over the fixed product family E²×P^m, codimension r activation of the two new directions occurs exactly at (m+2-r) ceil(sqrt(p+1)), for 1<=r<=m+1.

These constructive results survive even if all existing Hodge/Tate assertions are tomorrow independently proved. They do not prove either general conjecture. The proposed universal two-ended completion axiom does not clear the anti-wrapper and dual-pillar tests; it is an equivalent concatenation of Hodge on the specified arithmetic varieties and geometric Tate on their good finite fibers. We therefore do not nominate it.

## Reproducibility

`python verify.py` runs standard-library exact finite arithmetic: point counts, quaternion norm and commutator products, optimum integer budgets, isogeny equations, discriminant norm lattices, Künneth degree factors and modular-polynomial divisor-sum estimate. See [exact verification](verification.txt), [all rounds](verification-all-rounds.txt), and SHA256SUMS. Infinite-dimensional and arithmetic geometric theorems use their written proofs, not the finite checks.
