# Round LXXI — Campaign XX Phase 1: repair and anti-collapse crucible

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: NO-GO (Gates 4–5 not certified; selected law not refuted).** The one chosen candidate, conditional strict-prime half-escape, removes the fatal uniform binary-marker tube of LXX. The exact half law survives the tested asymptotic obstruction, but its zero-capture strengthening is refuted at the actual frozen scale by Fermat-product SLPs. The kernel certifies both exact limit-case collapses, real quadratic-family capture countermodels, an all-degree M2-conditional elementary mixed-bound theorem, and genuinely family-specific modular/sparse-root consequences. None proves an independent new second firewall-safe century pillar beyond M3 and the externally claimed H. The campaign retires Corridor C as a nomination route at this stage, without asserting impossibility or either M2/M3 false.

Base `ec7dbe7aea1c340a3502dd38ae84c4e31307c0b4`. Lean/Mathlib v4.37.1. [Primary-source firewall](firewall.md) · [Six-Gate decision](six-gate-audit.md) · [Lean crucible](../../../lean4_challenge/NextRiemannChallenge/CampaignXXPhaseOne.lean).

## 1. Preflight of both requested directions

The total-multiplicity candidate is not selected. At n=4 the exponents Ω−1 and ω−1 differ by one: it is not a literal frozen M2 projection. For singleton X and fixed negative z=−r (0<r<1), sourced Selberg–Delange predicts S_X~positive constant·X/(log X)^(1+r), while marked mass B can have either sign. The new kernel theorem proves

    S,B > 0:  ∃ |w|<1, S+(w−1)B=0  iff  S<2B,
               ∃ 0<w<1, S+(w−1)B=0 iff S<B.

Exact finite counterexample to naive signed extension: [4,8), z=−3/4 and actual three-gate SLP output 5 give S=1/2, B=1 and a zero at w=1/2. Half ambient prime capture holds in this window. This does not meet any arbitrary positive δ,C automatically. The primary-source analysis explains why proving that enough marked mass **at eligible gate lengths** exists is substantially harder than writing down the zero, and why the p=2 pole and bad-prime local factors require distinct treatment. No unverified asymptotic refutation is claimed.

## 2. Lock the single candidate: conditional strict-prime escape

For Ps any fixed nonempty admissible irreducible positive-degree, positive-leading integer polynomial family, define on W the actual strict prime tuple rows (every |P(n)| prime), and their partition into captured rows B and escaping rows A. A row is captured iff at least one evaluated prime divides the nonzero actual SLP output v. These are exactly the frozen LXX `primeTuples`, `capturedTuples`, `escapedTuples`. No binary nonprime complex marker is used as a domain. For every ε>0, require one family-fixed C>0 such that for all s, all `c : IntSLP s` with c.eval≠0, all real x≥2 with

    x ≥ exp(C (log(s+2))^(2+ε)),

both W = [x,2x)∩ℕ and W=[x,2x]∩ℕ, and all values P(n)≥2 on W, the single inequality

    max(1, |B|) ≤ |A|

holds. This is `CampaignXX.ConditionalStrictPrimeEscape`, not a new admitted target. The max prevents the empty strict-prime slice from satisfying the condition; the actual gate count and eventual threshold are unchanged. Repetitions in Ps do not affect either row set (kernel membership-invariance lemmas), so allowing all families is consistent with deduplication.

The exact equivalence `conditional_count_iff_primeSlice` says that this condition holds iff the finite prime-slice affine function |A|+w|B| has no zero in the open unit disk, including empty and zero-capture special cases. The binary u variable has been eliminated as an analytic requirement; the frozen evaluation at u=0 is only used as an exact representation of strict-prime row selection.

## 3. Adversarial cases on actual circuits, not just abstract counts

### Quadratic finite algebraic capture

For P=X²+1 and W=[4,8), the strict-prime input set is exactly {4,6} with prime values 17,37. The actual eight-gate circuit has register file

    1, 2, 4, 6, 16, 17, 36, 37, 629 = 17·37.

Every strict-prime row is captured. At input-scale [4,8] neither ambient prime 5,7 is captured; at [16,32] exactly one of {17,19,23,29,31}, and at [32,64] exactly one of {37,41,43,47,53,59,61} is captured. Both value-scale half inequalities hold. The c=1 circuit has the same zero input-scale capture count but both strict-prime rows escape. The actual marked-origin values are respectively 0 and 2. `landau_conditional_count_finite_failure` and `landau_conditional_count_finite_positive` check the candidate's finite count predicate literally. This is a stronger algebraic example than merely comparing two abstract subsets, but it is a finite stress test, not a violation of an unknown eventual C.

The general odd-power factorization gives a²+1 | a^(4k+2)+1. For a≥2,k>0, the latter is nonprime: trying to generate a whole algebraic chain of strict-prime outputs via this identity fails, because the old factor is proper. The genuine constant-free product trace of 4N−3 gates computes ∏_{j=1}^N (j²+1), capturing all these values with exact reuse. Its linear length does not meet the quadratic-log gate cutoff at x≈N. It does not establish optimal length.

### Unconditional eligible large-capture law

Classical Fermat prime divisors do not behave like random missing outputs. The module proves that for k≥0, the least prime divisor p_k of F_k=2^(2^k)+1 is prime, p_k>2^(k+1), and distinct k give distinct primes. The actual frozen `fermatProductSLP (k+1) : IntSLP (k+3)` computes a nonzero multiple of p_k (indeed it captures at least k+1 distinct Fermat prime divisors, not necessarily in one dyadic interval). For every C,ε>0, all sufficiently large k satisfy

    exp(C (log(k+5))^(2+ε)) < 2^k < p_k.

This is the real frozen scale, verified by the pinned asymptotic power/exponential lemma; even exp((log 2)(k+3)/2)<p_k for k≥3. Set x=p_k. There is a captured strict-prime singleton row at an eligible closed dyadic window for arbitrarily large x. `singleton_conditional_all_escape_refuted` is unconditional for **every** positive threshold constant and ε. Thus replacing half escape by *all* escape is genuinely false in the exact architecture. This says nothing about capturing more than half of any large window and does not refute QLPE or the selected half law.

## 4. What the mixed repair actually buys, and what collapses

All arrows below are kernel-proved without contradiction:

- `conditionalEscape_implies_QLPE` and `QLPE_iff_singleton_conditionalEscape`: the exact singleton closed-window law is nothing beyond M3.
- `conditionalEscape_implies_schinzelH`: set c=1 and choose an arbitrarily large positive half-open dyadic window meeting the family-fixed threshold. Nonempty prime support gives actual Nat.Prime values, not proper powers.
- `polyUFZTF_oneSlice_count_lower`: under frozen M2 the c=1 strict-prime slice already has the stronger X^(1−η) simultaneous count for every η>0 eventually, by frozen LXIII all-degree deletion. That count alone says nothing about how SLP divisors intersect the prime image.
- `schinzelH_iff_fixedOutputEscape`: dropping the uniform SLP-scaled dyadic condition and asking merely for arbitrarily large strict-prime tuples avoiding each fixed nonzero v is precisely Schinzel (all positive-leading polynomials eventually exceed |v|); not a viable new seat.
- `conditionalEscape_modularWitness`: one actual strict-prime tuple yields nonzero `IntSLP.modEval` simultaneously at every evaluated prime.
- `conditionalEscape_shiftedPrimeRootWitness`: for a polynomial-DAG F and actual seed SLP t with F(t)≠0, specialization consumes exactly k+s gates, so in an eligible window at least one simultaneous-prime tuple has F(t+|P(n)|)≠0 for each P. The proof uses actual `Polynomial.sub_dvd_eval_sub`, not a proxy polynomial evaluator. This is a new conditional *sparse prime-image* root witness in the package, not a proof or independence certificate for a previously unsolved general PIT or Shub–Smale pillar.

An exact partial mixed protection theorem delineates the gap. If D = Σ over distinct P of natDegree P, then on any positive-value window W and v≠0,

    |B| ≤ D · |primeFactors(|v|)|.

Proof: every captured strict-prime row lies in one of the integer polynomial level sets P(n)=p, where p is a genuine prime divisor of v. Each fiber has cardinality ≤deg P by polynomial roots via a genuine injective natural-to-integer map. A finite biUnion count gives the bound. For an s-gate IntSLP, 2^#{primeFactors} ≤ ∏p ≤ |v| ≤2^(2^s), hence **|B|≤D·2^s** exactly, using actual gate magnitudes.

Under M2, for every fixed family and every η>0 and all sufficiently large N, the strict-prime tuple count is at least N^(1−η). Therefore `polyUFZTF_elementary_mixed_escape` proves the proposed finite half-escape conclusion whenever

    2D·2^s < N^(1−η).

For 0<η<1 this amounts to a logarithmic gate-count range, whereas the frozen eligibility allows s as large as exp((log N/C)^(1/(2+ε)))−2. The two regimes differ drastically. Neither naive ambient QLPE nor the elementary global factor-magnitude estimate supplies the missing distribution of divisors across prime-value polynomial fibers. The finite countermodels establish failure of marginal-only inference, not a ZFC nonimplication of two universal conjectures.

## 5. Adjudication

The 1,187-line module contains 86 new named theorem declarations (43 root-level, six degree/magnitude theorems in the existing LXX namespace, 37 crucible statements). No new candidate enters the frozen challenge. The selected half law is not proved, contradicted, or proved equivalent to M2+M3 in full. Gate 1 survives the tested asymptotic counterexamples only; Gate 4 lacks an independent second firewall-safe pillar beyond already credited M3 and claimed H, and Gate 5's strongest-comparator/independence requirement is not earned. The direct mixed consequences are useful but not a second independent open target. This is an honest ceiling of the nomination campaign, not a theorem that all future work in Corridor C is impossible.

The single Campaign XXI recommendation is **noncommutative rational DAG identity certificates × native proof compression**, with the exact comparator exclusions in the firewall. No Phase-2 GO and no SSS+ promotion. See [verification.txt](verification.txt).

Fresh local replay: 7,613 build jobs (including the targeted Fermat library dependency), 0 warnings, 0 errors; 1,270/1,270 named theorem dependency audits within {propext, Classical.choice, Quot.sound}; 33/33 SHA-256 entries; 1,135 inherited historical conjecture blobs and all locked files unchanged.
