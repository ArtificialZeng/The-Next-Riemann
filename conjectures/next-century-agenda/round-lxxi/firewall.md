# Round LXXI — Campaign XX dated primary-source and comparator firewall

**30 December 2026 UTC.**

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

A claim on record is not an accepted proof, and an exact scope match is not global novelty certification. The [LXX three-corridor firewall](../round-lxx/firewall.md) still applies. This round screens both requested repairs, then locks **one** selected candidate, the conditional strict-prime half-escape law. No original Master seat is edited. No unverified external claim occurs in the kernel proofs.

## 1. Screen direction (i): total multiplicity, signed Selberg–Delange mass

Primary sources: [Delange, Acta Arith. 19 (1971)](https://doi.org/10.4064/aa-19-2-105-146); de la Bretèche–Tenenbaum, [*Remarks on the Selberg–Delange method*, Theorem 1.2 and (1.10)](https://arxiv.org/pdf/2010.12929), Acta Arith. 200 (2021). For the fixed singleton P=X and fixed real z=−r, 0<r<1, their hypotheses apply to f(n)=z^Ω(n) via the multiplicative Dirichlet-series factorization. Dividing the standard asymptotic by z and taking the dyadic difference gives a positive leading term

    S_X(-r) ~ H(-r) X / ((log X)^(1+r) Γ(1-r)),
    H(z)=∏_p (1−1/p)^z / (1−z/p).

This statement is a sourced analytic comparator, not a new Lean formalization of Selberg–Delange. It holds for fixed r, not for r varying without estimates.

For actual marker d_v(n)=1 if some polynomial value divides v, including nonprime rows, put signed captured mass B(z)=Σ over marked rows z^eΩ(n). Then the marked sum is exactly S(z)+(w−1)B(z). For real S,B>0 its unique root w=1−S/B is in the open unit disk iff S<2B; it is in (0,1) iff S<B. Both sharp algebraic criteria are kernel-checked in this round (`signed_capture_disk_root_iff`, `signed_capture_positive_root_iff`). If B<0 and S>0, the root is real >1 and its distance from 1 is S/|B|; a fixed-radius tube must also account for this sign.

The physical obstruction would require |B(−r)| at least order X/(log X)^(1+r) for arbitrarily large eligible x and arbitrarily small r in the proposed family-fixed tube, not simply one captured prime. An integer equal to the product of enough distinct dyadic primes would have pure prime support in [X,2X) because products of two such primes exceed 2X for X>2; the arithmetic signed root could occur even below half ambient prime capture. But naive synthesis costs at least on the order of that many operands and does not supply the required gate budget. No proof that *all* faster SLPs are impossible is claimed either. The known factorial-multiple constructions below do not supply eligible s on the frozen 2+ε scale. A finite window or a fixed integer v cannot resolve the universal asymptotic quantifiers.

Concrete kernel preflight: n=4 has Ω−1=1 but ω−1=0. On [4,8), z=−3/4 makes the total-multiplicity sum 1/2. The actual three-gate division-free SLP computing 5 contributes B=1 (one of the two primes), and at w=1/2 the rational partition is zero. This exactly demonstrates the signed mechanism, but neither the unknown family-fixed δ nor the large-scale threshold is met by assertion. It is not an asymptotic refutation.

Local Euler factors: for one multiplicative integer variable the factor 1/(1−z/p) has pole z=p; p=2 limits the natural singleton domain, not the small negative-near-zero real segment. Under the good-prime simple-disjoint-root hypothesis for a fixed polynomial family, if r_p counts distinct roots modulo p, the p-adic local expected z-weight is

    1−r_p/p + r_p(1−1/p) z/(p−z)
      = (p−r_p+(r_p−1)z)/(p−z).

Thus r_p≥2 gives a negative local root −(p−r_p)/(r_p−1), and admissibility r_p<p does not prescribe a family-uniform radius. However r_p≤total degree for fixed Ps; this observation by itself does not produce accumulation at zero within *one* fixed family. Bad, repeated, or shared modular roots require separate valuation analysis. [Henriot 2012, uniform Nair–Tenenbaum bounds](https://arxiv.org/abs/1102.1643) and [Nair 1992](https://doi.org/10.4064/aa-62-3-257-269) concern nonnegative multiplicative polynomial-value bounds and do not give this complex signed fixed-family partition or moving SLP marks.

Replacing ω by Ω is not a literal projection to frozen PolyUFZTF at w=1. A zero-free origin slice may imply Schinzel without the frozen proper-power deletion argument, but that is not an independent new M2 bridge. Direction (i) therefore remains **unselected**: it has the explicit signed-mass danger and no eligible asymptotic violation established, nor a new independent second frozen pillar. We do not label it disproved or add a second conjecture.

## 2. Screen direction (ii): conditional strictly prime polynomial-family escape

### Classical and quantitative SLP comparators

- Brown, [*Lower Bounds for Straight Line Factoring* (2010)](https://eprint.iacr.org/2010/047.pdf), §5, already studies degree of prime capture versus minimum SLP length on dyadic prime sets. This is a closest antecedent for the frozen QLPE interface. Cheng (2004), [ultimate complexity of factorials](https://doi.org/10.1016/j.tcs.2004.06.020), and the Shub–Smale factorial-multiple problem are not new targets. [Alekseev–Grigoriev–Hirsch–Tzameret](https://arxiv.org/abs/1911.06738) already gives Shub–Smale-to-IPS binary value principle consequences, so rebranding this bridge is not acceptable.
- Zhang [arXiv:2610.28338v2, Oct 22](https://arxiv.org/abs/2610.28338v2) reports factorial-multiple length exp(O((log N)^(2/3)(loglog N)^(1/3))); [arXiv:2610.36588, Oct 27](https://arxiv.org/abs/2610.36588) reports exp(C sqrt(log N loglog N)) under a fixed zero-free strip (RH sufficient). As audited in LXIV, if valid they rule out exponents below 3/2 unconditionally and below 2 conditionally in an all-prime-capture escape threshold. At exponent 2 the loglog factor prevents the simple contradiction, and at 2+ε they do not furnish a refutation. For polynomial values of fixed degree, using factorial multiples up to O(X^d) has the same asymptotic exponent barrier. An upper construction is not a proved lower bound or proof of inability to find eligible captures.
- Shunia–Prunescu, [arXiv:2610.13365, Oct 9](https://arxiv.org/abs/2610.13365), gives short recurrences for nth primes and prime/twin counts but uses division, exponentiation, remainder and truncated subtraction, outside the exact frozen ±,× IntSLP.
- Ibarra–Moran's [1983 probabilistic arithmetic SLP equality paper](https://csaws.cs.technion.ac.il/~moran/r/PS/ibarraMoranProbSL.pdf), Lemmas 2.3–2.6, already uses modular tests and magnitude to give polynomial-bit modulus witnesses, not a deterministic quasipolynomial *numeric* prime cutoff. Frozen QLPE already gives a deterministic small-prime modular test and consecutive-root Shub–Smale lower bounds in Round LXIV. The new conditional theorem of this round on **a simultaneous prime tuple** and shifted prime-image roots is a more restricted mixed witness, not a second independent general PIT or Shub–Smale pillar.

### Arithmetic and post-gln priority

- Xiao, [full Schinzel H claim, June 9 2025](https://www.preprints.org/manuscript/202505.0651/v2), [Bateman–Horn claim, Dec 31 2025](https://www.preprints.org/manuscript/202512.2666), both unrefereed. Do not treat them as accepted. Specific source-level defects: the first §3 (3.8)→(3.9) periodic substitution for |μ(f(n))| fails even f(n)=n at n=2 versus 4 mod 2; for the second, the absolute-error series in Eq. (4)/(25) already has summands tending to one for f(n)=n and each fixed 0<z<1 (since N_f(d)=1 and its root representative is d). These are defects in the supplied arguments, not refutations of the conjectures. Under the deliberately stricter no-priority-collision rule Schinzel is still not counted as a fresh independent seat. [DeepMind's Schinzel statement](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/Wikipedia/Schinzel.lean) is research-open and unproved, not a solution.
- [Browning–Sofos–Teräväinen v2, May 21 2026](https://arxiv.org/abs/2212.10373v2) averages across coefficient heights, not a fixed arbitrary family at its eventual threshold. [OpenAI family 020](https://github.com/openai/math/blob/main/lean/docs/020.md) concerns positive density of power-free polynomial values for degree ≥4, not strict-prime tuple counts. [OpenAI family 116](https://github.com/openai/math/blob/main/lean/docs/116.md) concerns noncommutative formula PIT, not the present integer DAG.
- Rechecked [gln Challenge](https://raw.githubusercontent.com/constantterm/gln/main/Challenge.lean), [OpenAI math CONTENTS](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md), and the pinned [Formal Conjectures repository](https://github.com/google-deepmind/formal-conjectures). No literal matching mixed prime-tuple/SLP half-capture theorem was located. This is a scoped negative result, not a global proof of novelty. The earlier withdrawn Goldbach/twin claims, conditional Landau claims and direct Chowla/shifted-prime claim exclusions in the previous firewall are unchanged. gln's multiplicative Langlands/GRH claims do not by themselves imply simultaneous fixed-family polynomial-prime distribution with an adaptive SLP divisor mark.

## 3. Selection and anti-collapse criterion

Select only `ConditionalStrictPrimeEscape`: family-fixed C, every real x satisfying exactly frozen quadratic-log threshold; nonempty prime tuple support and actual majority escape encoded by one max inequality. Fixed output and arbitrarily large n is too weak: the Lean equivalence `schinzelH_iff_fixedOutputEscape` proves it is merely Schinzel, since all evaluated values eventually exceed |v|. The singleton conditional slice is exactly QLPE. These are two independent *collapse tests*, not a proof that the full family-qualified uniform law is equivalent to either.

M2 provides the lower count X^(1−η), but not the relative distribution of captured prime values of a family. The exact new finite root fiber estimate and SLP magnitude give B≤D·2^s (D total degree after dedup); hence M2 suffices for strict-majority escape on the actual window if 2D·2^s < X^(1−η). It only controls logarithmic gate counts, far below the desired exp((log X/C)^(1/(2+ε))) gate range. A nontrivial *joint* obstruction is needed beyond the marginals, rather than another restatement of H or QLPE.

The eight-gate Landau product, the odd-power compositeness obstruction, and the actual arbitrarily large eligible Fermat-prime captures are new kernel calibrations in this package; the Fermat prime-divisor congruence and pairwise coprimality themselves are classical pinned Mathlib, not original number theory. The all-escape strengthening is false, but no proof refutes the selected half law at its eligible scale.

## 4. Single next frontier if NO-GO

Choose **noncommutative rational DAG identity certificates × native proof compression**, not another polynomial-prime marker. A genuine proof-size/identity-witness interface must go beyond [Ren–Wang–Zhong, ITCS 2026 Theorem 20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.html), plain formula identity testing or an artificially expanded DAG.

Priority hazards to carry into Campaign XXI: [Arvind–Joglekar, revised Oct 2](https://arxiv.org/abs/2609.37319v2), PSPACE for noncommutative rational DAG identity, distinct from polynomial-time formula results; [Goel, Dec 4 Hexagon](https://hexagonmath.org/2612.00453v1), claimed dynamic versus expanded static noncommutative proof-system gaps, not unrestricted EF length lower bounds; [Chatterjee et al., ECCC 2026/100](https://eccc.weizmann.ac.il/report/2026/100/), claimed NC noncommutative rank; [commutative rank PTAS in NC³](https://eccc.weizmann.ac.il/report/2026/185/); [Tyagi, Dec 24 Hexagon](https://hexagonmath.org/2612.07273v1), claimed dimension-dependent rank ratio bound and odd-dimensional sharp examples. None may be silently re-nominated. The proposed next *research corridor* is not itself a new conjecture or a certification that it has two independent open pillars.
