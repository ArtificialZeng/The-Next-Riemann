<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Campaign XXIX · Phase 1 — Spectral flat routing

**Round LXXXVII, 31 December 2026 UTC. Outcome A: NO-GO / REFUTED.** Odd majority defeats a single weighted affine assignment even before charging its tail penalty. The refutation is not of FEI or XOR log-rank. No claim is made that every possible unification fails.

[Lean proof](../../../lean4_challenge/NextRiemannChallenge/CampaignXXIXPhaseOne.lean) · [Comparators](firewall.md) · [Six gates and executable screen](six-gate-audit.md) · [Verification](verification.txt)

## One object, one price

For f on the binary n-cube use signs (−1)^f, normalized Walsh coefficients and p(a)=f̂(a)². Write s for the number of nonzero coefficients, L=log₂ s and A for the positive-mass frequencies other than zero. In particular s≥1, even when n=0.

A routing chooses one output bit b of probability at most 1/2, then assigns each a∈A a coset Fₐ=xₐ+Uₐ of codimension dₐ in that fibre. Require a to annihilate Uₐ, so its character is constant on Fₐ. Repeated and overlapping cells are allowed. At each input x charge

    Σ_{a∈A : x∈Fₐ} 2^(−dₐ) ≤ 1.

This is the reciprocal of the size of the annihilator, not of the input cell. A cell can host up to its number of constant characters. There is no demand to partition the inputs. The zero-frequency symbol is free. A singleton reused by every live frequency always fits; constant functions have empty traffic (routing_exists).

**SpectralFlatRouting**, the single failed proposal: there are C>0 and c∈ℕ such that for every n and f there is one routing with

    Σ_{a∈A} p(a) dₐ exp(dₐ/(1+L)^c) ≤ C Σ_a p(a) wt_B(a)

for every linear basis B of frequency space, where wt_B counts nonzero coordinates. Equivalently compare with the cheapest frame. Requesting a separate routing for each frame would not fix the obstruction. This price uses a single exponential moment, not two independent target inequalities. It rewards short descriptions on average and penalizes expensive tails relative to log sparsity. The character condition motivates capacity; the impossibility result and even the projections do not need that extra condition.

## Why the two projections work before refutation

**Entropy.** Integrating load gives Σ 2^(−2dₐ) ≤ Pr[f=b]. Take lengths 2dₐ and length zero at DC. Rather than pay an extra bit even for nearly constant functions, use log t ≤ t−1 with the excess Kraft mass. The minority probability is at most 1−p(0) ≤ Inf. Thus entropy in bits is bounded by twice the moment plus Inf/ln 2. Applying the price in the standard frame gives FEI constant 2C+1/ln 2. See routing_kraft, entropy_le_moment and routing_implies_FEI.

**Affine XOR log-rank.** Extend an independent subset spanning the actual Walsh support to a basis. Every supported frequency then has weight ≤s, independent of padding. When s≥2 the live set is nonempty. Weighted averaging with the common mass factor 1−p(0) gives some live cell of tariff ≤Cs. Its codimension is at most (C+ln 2)·2^c·L^(c+1), by taking logs (d=0 is immediate). This is the native monochromatic affine target in routing_implies_xorLogRank. The known polynomial relation to communication and parity trees is cited, not re-formalized. Neither projection uses the contradiction.

## The decisive geometric failure

In any coset choose a point of minimum weight. Restrict directions to the zero coordinates of this point. This map is injective: otherwise one could flip a nonempty subset of its ones and no zeros. Hence every codimension-d coset meets weight ≤d, and by complementation also weight ≥n−d. In dimension 2m+1 a monochromatic majority flat must cost at least m+1. Fixing m+1 zeros attains this exactly (majority_flat_sharp).

Odd majority is balanced. Thus **all** spectral probability lies off zero. Even assigning each live frequency an arbitrary monochromatic flat, with either label and no capacity, costs at least n/2 on average. But monotonicity identifies each flip influence with its singleton coefficient. Parseval and Cauchy–Schwarz give total influence ≤√n. Consequently **every odd n>4C² fails**, for every exponent c. See majority_linear_price_impossible and spectralFlatRouting_refuted.

The obstruction also blocks the closest spatial comparator: in any exact nonnegative affine expansion of either majority fibre, each positive cell lies in the fibre and the total weighted mass is 1/2. Its weighted codimension is at least (n+1)/4. Thus no uniform linear influence price exists even with overlaps (majority_conical_lower and conical_price_obstruction). This does not contradict an entropy upper bound in terms of that larger cost.

## Boundary controls and next question

* AND has singleton minority; for n≥2 the first moment divided by influence is 2(1−2^−n) in every frame. Its full ratio gets a factor exp(n/(1+n)^c), bounded for c≥1 but unbounded for c=0. This design does not charge all inputs the depth of a rare certificate.
* Nonconstant parity needs one monochromatic hyperplane, has zero entropy, and has s=1. Its tariff is e, while its minimum frame influence is one. Constants cost zero. Split inner product has flat spectrum, s=2^(2m), and influence m in every frame; even singleton routing costs at most 2e times influence for c≥1. These are direct calculations, not additional kernel theorem claims.
* All small-cube diagnostics and larger gadget tests are separated from the universal negative proof in the replay. The negative result prices **exact monochromatic support**. A future investigation could ask whether a signed or approximate spectral code can recover one exact affine certificate without demanding one for every live frequency. That missing extraction would need a new proof; it is not a replacement conjecture here.
