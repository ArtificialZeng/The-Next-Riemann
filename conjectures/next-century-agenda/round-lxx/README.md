# Round LXX — Campaign XIX Phase 1: the mixed prime-escape tube crucible

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO / REFUTED.** One post-gln candidate is tested, not admitted. The candidate fits a single joint generating function and independently projects onto the exact frozen M2 PolyUFZTF and M3 QLPE. Its extra uniform strict-prime marker, however, has a complex zero arbitrarily close to the origin even for the admissible degree-one family [X] and the zero-gate IntSLP computing 1. The kernel also certifies an exact genuine mixed-cell countermodel with matching separate marginals, and the exact singleton-slice equivalence to QLPE. This round neither refutes nor proves M2/M3 and does not nominate an SSS+ seat.

Base: `234956cafd6a0c845250957d4b23571b58755679` (v2.3.0). Lean 4.37.1 / Mathlib v4.37.1. See the [dated firewall](firewall.md), [six-gate decision](six-gate-audit.md), and [kernel module](../../../lean4_challenge/NextRiemannChallenge/CampaignXIXPhaseOne.lean).

## 1. The one candidate, exact quantifiers

The screen selects **Corridor C**, fixed polynomial-value arithmetic × constant-free algebraic complexity. For a nonempty positive-leading irreducible admissible list Ps of pairwise nonassociate integer polynomials, a real scale x≥2, and a window W, set

- e(n) = Σ over P in Ps of (ω(|P(n)|)−1), exactly the frozen natural-subtraction exponent in `PolyPartition`;
- b(n) = 0 if every |P(n)| is a genuine prime, 1 otherwise (not a prime-power proxy);
- d_v(n) = 1 if at least one |P(n)| divides the nonzero integer v, and 0 otherwise (on strict-prime rows this is prime capture);
- `Z(Ps,W,v;z,u,w) = Σ over n in W of z^e(n) u^b(n) w^d_v(n)`.

W consists of natural n in either [x,2x) or [x,2x]. Both endpoint conventions are explicitly quantified, so no endpoint substitution is used in the projections. In the half-open integer case its cardinality is x; division by x is the frozen M2 normalization and does not change zeros. The formulation uses actual IntSLP gates and actual polynomial values, rather than Boolean indicators whose truth is assumed.

Let Tδ denote the open complex δ-neighborhood of the real segment [0,1]. The **Mixed Prime-Escape Tube (MPET)** assertion is:

For every such family Ps and every ε>0, there exist δ>0 and C>0 such that every gate count s and every frozen IntSLP c of exactly s gates with v=c.eval ≠ 0, every real x≥2 satisfying

    x ≥ exp(C · (log(s+2))^(2+ε)),

and both W conventions, whenever all P(n)≥2 on W, obey

    Z(Ps,W,v;z,u,w) ≠ 0   for every z,u∈Tδ and w∈Tδ ∪ {w : |w|<1}.

The **single** statement `CampaignXIX.MixedPrimeEscapeTube` asks for a zero-free joint analytic domain with the original arithmetic scale and the original gate budget. The binary u marker is introduced to remove prime-power pollution when recovering the exact QLPE prime count; treating this as harmless was the dangerous premise. The w unit disk is chosen for the exact half-mass threshold, not as a proxy for primality.

## 2. Counterexample first: collapsing a rare event to one binary marker destroys the tube

The theorem `affinePartition_disk_iff` proves exactly, for natural counts a≥0, b>0,

    (∀ |u|<δ, a+b u ≠ 0)  iff  δ ≤ a/b.

The proof exhibits the unique root −a/b, whose distance from 0 is a/b. The boundary equality is permitted for an open disk. This uses actual complex absolute value and elementary field arithmetic.

Take Ps=[X] and c=IntSLP.one (s=0, v=1). The family is irreducible, admissible, pairwise nonassociate and satisfies positive values at every n≥2. For W=[N,2N) and z=w=1 the full joint function reduces *exactly* to

    Z(1,u,1) = a_N + (N−a_N) u,
    a_N = #{p prime : N≤p<2N}.

The pinned Mathlib elementary Chebyshev bound θ(y)≤(log 4)y gives

    a_N log N ≤ θ(2N) ≤ 2(log 4)N.

The Lean theorem `exists_dyadic_prime_density_ratio` shows for every δ>0 and every natural cutoff B there exists N≥max(B,2), with N−a_N>0 and a_N/(N−a_N)<δ. Its proof can choose N with

    log N > 4 log 4 + (4 log 4)/δ + 1,

so no PNT, RH, Langlands, or external claim is necessary. The exact complex root u=−a_N/(N−a_N) lies in Tδ near endpoint 0. In particular N may be larger than the frozen quadratic-log threshold for s=0 and any proposed C. The pointwise positivity and admissibility hypotheses are verified, not waived.

The kernel-checked unconditional conclusion is

```lean
theorem mixedPrimeEscapeTube_refuted : ¬ MixedPrimeEscapeTube
```

This is an analytic asymptotic counterexample for every possible proposed δ and C, not a finite root plot or an example below an unspecified asymptotic cutoff. It is also a reusable warning: coarsening a sparse arithmetic event to a single Bernoulli marker can force a near-endpoint zero even while the original high-degree polynomial remains zero-free.

## 3. Independent projections and genuine mixed-cell calibration

The following projections are proved *without using the refutation*:

- `mixedTube_implies_polyUFZTF`: fix c=1 and ε=1, set u=w=1 and take half-open integer dyadic windows. The joint numerator is literally N·PolyPartition Ps N z, with all family/positivity/quantifier requirements intact.
- `mixedTube_implies_QLPE`: choose [X], the closed real dyadic window, z=1,u=0. The selected rows are exactly frozen `dyadicPrimes x`, not prime powers. The partition is A+B w, where A,B count escaping and captured primes. Its disk zero-freeness is exactly 2B≤A+B; the zero-capture case uses Bertrand to ensure nonempty prime support. The identical ε,C,s,c,x threshold is retained.
- `mixedTube_implies_schinzelH`: the first projection followed by the already frozen all-degree proper-power deletion theorem.
- `mixedTube_mixed_slice`: for the **same** arbitrary family and eligible c, the strict-prime slice has A>0 and B≤A. It cannot hold vacuously on an empty prime tuple set. This is the intended two-pillar mixed-sector consequence.

These conditional derivations establish that the statement was not a toy with no mathematical reach; they do not earn an open-pillar credit after the antecedent is disproved.

A concrete nondegenerate positive slice is [X] on the closed [2,4] window, with the actual one-addition IntSLP computing 2. The ambient primes are 2 and 3, one of which is captured. The open w unit disk is exactly zero-free; the half-boundary is attained. The theorem `QLPE_iff_singletonSlice` shows this projected singleton zero-free law globally is **equivalent** to QLPE, not a new cross-continent conjecture.

The mixed sector itself is not just a product of independent marginals. For Ps=[X,X+2] and W=[20,40), actual binary IntSLPs of at most 11 gates compute 23 and 29. The ambient dyadic primes are {23,29,31,37}; each SLP captures one, strictly below half. There is exactly one twin input, n=29. The capture rows in W are respectively {21,23} and {27,29}; both have count two. Hence the full univariate w marginal at z=u=1 agrees between the two systems, and the entire (z,u) marginal at w=1 agrees exactly (not just two moments). Nevertheless

    Z(Ps,W,29;1,0,0) = 0,
    Z(Ps,W,23;1,0,0) = 1.

The theorem `mixedMarks_sameMarginals_differentJoint` verifies these function equalities and joint-cell values in the actual partition. This is a finite countermodel to reconstruction from independent mark marginals, not a claim that either frozen conjecture's eventual threshold is violated. It pinpoints the correlation information a future law would need.

## 4. Result and discipline

60 new named kernel theorems in one 835-line module (line count subject to exact verification), 1,184 cumulative. All 23 prior Lean files, the third-party license, historical round files and locked root README remain unchanged. All six gates are adjudicated in [six-gate-audit.md](six-gate-audit.md). No new century target appears in the frozen spec. The falsified candidate is retained only inside the crucible with its unconditional refutation theorem.

The sole recommended Campaign XX pivot is to keep the actual strict-prime **conditional** slice as the object of study, deleting any uniform open complex neighborhood in the binary nonprime direction. One must first test whether genuine family-specific capture obstruction at the original QLPE scale can be shown independently of the two marginals. Empirically rescaling the marker by its own observed rare-event density would hide the target count and is not an admissible cure. No Phase-2 GO or additional seat is authorized by this report.

See [verification.txt](verification.txt) for the fresh build and full kernel audit.

Fresh local replay: 6,935 build jobs, 0 warnings, 0 errors; 1,184/1,184 named theorem dependencies within {propext, Classical.choice, Quot.sound}; 32/32 SHA-256 entries; 1,131 inherited historical conjecture blobs and all locked files unchanged.
