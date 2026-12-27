# Round XXXIX — PPCC Campaign V, Phase 3 and final portfolio decision

**Master Open Flagship #10: PPCC, SSS* track, provisional Open *.** Campaign V (XXXVII–XXXIX) closes. The original 4D stationary weak-coupling bound has not been refuted, but remains unproved. The optional time-slice-smearing extension is separately open. The exploratory second SSS+ nomination is not earned: a genuinely nontrivial interacting 4D continuum planar sector and exact matched reconstruction remain additional hypotheses. No proof of the complete Clay Yang–Mills problem, area law, convergent genus expansion, or fourth independent major pillar. The nine previous Master seats are unchanged.

[中文摘要](README.zh.md) · [Final verdict and quantifier comparison](final-audit.md) · [2027–2127 blueprint](century-blueprint.md)

| Manuscript | Main results |
|---|---|
| [SU(N) real-trace source disk](real-trace.md) | All N>=2, joint complex real/imaginary fundamental source disk abs(z_R)+abs(z_I)<=1/32, all determinant windings via Jacobi complementary minors, tail Schur complements and classical Borodin–Okounkov. Extension to exponentially weighted powers of one holonomy. Actual tilted critical 2D Wilson source zeros approach zero by GWW nonanalyticity, without refuting the original 4D band. |
| [SU(N) commutator](commutator.md) | Actual all-rank holomorphic disk radius 1/(4e), locally uniform partition-generating-function limit, rigorous real disk 1/(100N), actual rational Rouché certificates at N=2,3,4. Full real/mixed-source fixed disk unresolved; exact relative Cauchy–Schwarz loss exp(N²abs(z)²/4), showing why a dimension-zeta majorant alone cannot prove it. |
| [Slice smearing](slice-smearing.md) | Explicit spatial-staple SU(N)-valued invertible ODE, exact OS time support, linearized spatial heat multiplier and time-discrete free-resolvent matching; finite 4D perimeter and strictly positive separated covariance in the quadratic benchmark; uniform connected Dyson–Wick expansion and nontrivial positive Gaussian planar continuum surrogate. Not interacting 4D YM. |
| [Center and physical spectra](center-sectors.md) | Exact center character projections and winding selection, density in every physical finite-torus sector under bare or equivariant flowed words; precise order-parameter falsification threshold, thermodynamic/matched limit and external charge boundary. |
| [Final audit](final-audit.md) | Locked core and typed optional PPCC-Smear, complete conditional reduction and quantifier comparator table. Honest SSS* admission with actual remaining gates. |
| [2027–2127 research program](century-blueprint.md) | Five concrete post-proof programs with milestone objects, falsifiers, and dependencies. |

## Principal final-stage theorems

**Real source:** The nonzero-winding sector divided by the zero sector is bounded by 2 q_N^abs(ell), q_N=3 exp(15N/128)2^-N, for N>=5 on the joint source ball of radius 1/32. The total relative error is less than 44/53. This is a relative complex estimate, not a heuristic determinant-instanton approximation. Small ranks use a half-plane argument.

**Slice benchmark:** for a spatial loop current J and fixed physical positive heat time tau,

    V_tau(t)=integral d³p/(2pi)^3 |Jhat(p)|²
       exp(-2 tau |p|²) exp(-sqrt(|p|²+m²)|t|)/(2 sqrt(|p|²+m²)),

which is finite at zero and positive at finite t for a nonzero loop current. The exact traceless Gaussian planar covariance at degree four is g⁴(1-N^-2)V_tau(t)²/2 with a uniform O(g⁶) remainder for the full group-valued surrogate. The lattice temporal kernel converges to this formula with spatial heat smoothing; no temporal links are flowed. Genuine interacting 4D nondegeneracy and spatial finite-radius all-order control are not established.

The commutator real-source question remains a high-priority tractable mathematical target, not a reason to announce unearned SSS+. A shrinking-source example at a different 2D critical coupling is explicitly outside core PPCC.

## Reproducibility

Run `python verify.py` (standard library only) for exact arithmetic, including all three commutator Rouché disks, complementary minors, inverse identities, center charges, partition coefficients, temporal resolvent and Wick formula. `explore-slice.py` separately uses NumPy for floating quadrature, not a mathematical certificate. See [exact verification](verification.txt), [all rounds](verification-all-rounds.txt), [numerical calibration](numerical-slice.txt), and SHA256SUMS. The three-round campaign produces conditional deductions and unconditional scoped theorems; finite scripts do not prove the conjecture or certify historical prestige.
