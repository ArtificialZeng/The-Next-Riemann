# Round LXII — What the frozen diagonal zero-free conjecture actually implies

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

Baseline: `7d58b0a894fd02e40b1b033ebdac9e9772deaabe`. The subject is the exact frozen Lean proposition `NextRiemannChallenge.PolyUFZTF`, not the historically stronger joint multivariate conjecture or a version uniform in the height, degree, or length of the polynomial family. **Outcome A (conditional implication closure; no fixed-family counterexample located).** The following is a **conditional implication audit**, not a proof of PolyUFZTF or of any classical prime conjecture without that hypothesis.

## 1. Counterexample-first: what must be falsified?

For a fixed nonempty, irreducible, positive-leading-coefficient, pairwise nonassociate admissible list \(P_i\in\mathbb Z[x]\), put
\[
 E(n)=\sum_i(\omega(P_i(n))-1),\qquad
 A_X(z)=\sum_{X\le n<2X}z^{E(n)},\quad Z_X(z)=A_X(z)/X,
\]
where \(X\) is a positive integer and all evaluations are at least 2. Here \(\omega\) counts **distinct** prime factors. Then \(A_X\) has nonnegative integer coefficients, \(A_X(1)=X\), and \(a_0=A_X(0)\) counts simultaneous prime-power tuples. It follows exactly that no root lies in \((0,\infty)\); a root at 0 is possible precisely when \(a_0=0\). For a finite polynomial with \(a_0>0\), compactness gives a positive distance of its zero set from \([0,1]\), but the distance can shrink with \(X\). This is the issue the frozen quantifiers ask about.

**Moving-family CRT attack.** For any prescribed finite dyadic interval, select distinct primes \(p_n,q_n\) for every integer in it, and choose \(A\) by CRT with \(A\equiv-n\pmod{p_nq_n}\), taking a large positive representative. The singleton monic linear family \([x+A]\) is primitive, irreducible and admissible; every value in that interval has at least two distinct prime factors. Thus \(Z_X(0)=0\) exactly. This refutes an eventual threshold uniform over all shifts but not the frozen statement, which chooses its threshold after fixing the family. The earlier locked Round XV has related moving-height counterexamples. One cannot exchange the order of the quantifiers.

**Local coverage attack.** At a prime \(p\), write
\[
 L_p(z)=p^{-1}\sum_{a\bmod p}z^{\#\{i:p\mid P_i(a)\}}.
\]
Admissibility gives \(L_p(0)>0\), including when many polynomials vanish at the same residue. With mutually distinct \(p-1\) occupied residues and exactly one polynomial at each such residue, this factor is \((1+(p-1)z)/p\) with root \(-1/(p-1)\). Alternatively, repeated coverage of a residue gives higher powers of \(z\), not independent factors. These are exact local roots, **not** automatically roots of \(Z_X\). For fixed total degree \(D=\sum_i\deg P_i\), primitivity and the finite-field root bound imply at most \(D\) occupied residues modulo each prime. Hence on \(|z|\le1+u\),
\[
 |L_p(z)-1|\le(D/p)(1+(1+u)^{\#P_i}).
\]
All sufficiently large \(p\) therefore have no local root on this disk. Every remaining finite local polynomial is positive on \([0,1]\); the minimum of their tube widths is positive, and may depend strongly on the family. Thus even infinitely many local factors cannot by themselves supply a sequence of local zeros approaching \([0,1]\) for a *fixed* family. Global large-prime correlations and the rare corner \(a_0\) are not modeled by this argument.

**Asymptotic screen.** For the single linear family \([x]\), standard uniform Selberg–Delange asymptotics give the correct positive benchmark. Write \(S_X(z)=z Z_X(z)\) and \(G(z)=\prod_p(1+z/(p-1))(1-1/p)^z\). On fixed compact complex sets, \((\log X)^{1-z}S_X(z)=G(z)/\Gamma(z)+O(1/\log X)\) (subtract the endpoint summatory asymptotics). Both sides vanish at zero, so dividing their holomorphic difference by \(z\) preserves uniform convergence on smaller compact disks by the maximum modulus principle. The limiting function is \(G(z)/\Gamma(1+z)\). The product converges normally and is nonzero off the individual zeros \(-(p-1)\), and \(1/\Gamma(1+z)\) has zeros only at the negative integers. Thus in a sufficiently small fixed compact stadium around \([0,1]\), the limit is bounded away from zero and so are the normalized polynomials for all large \(X\). This invokes the classical Selberg–Delange theorem; see the shifted-factor-count mod-Poisson benchmark of [Kowalski–Nikeghbali, §4](https://arxiv.org/abs/0905.0318). The proof does not transfer this multiplicative single-variable formula to shifted tuples. For several polynomials, a Bateman–Horn prediction at \(z=0\) is only a real-point prediction; positivity of the singular series or an asymptotic on the positive real axis is not complex-uniform zero exclusion. A growing family with high coverage shrinks the local factor's safe tube in the example above, but gives no fixed-family refutation. The exact numerical screen supplied separately uses integer coefficient histograms and approximate complex roots with residual diagnostics; it cannot prove the limiting conjecture survives. No exact fixed-family counterexample has been found by these tests.

### Reproducible finite screen

The script [zero_screen.py](zero_screen.py) computes exact arithmetic coefficient histograms using a distinct-factor sieve, with independent trial-division checks. For the quadratic it uses the exact root residue classes of \(n^2+1\) modulo each prime up to the square root of the maximum evaluated value, and counts any residual prime once. The CRT families are fixed once the number of shifts is chosen; their exact shifts, primes, and primorials appear in [screen.json](screen.json). For each prime up to the family size plus one, every residue but zero is deliberately covered; for larger primes there are fewer shifts than residues. All are admissible, with distinct monic linear forms. The four moving singleton holes are separate explicit CRT constructions.

| Family | Max degree in 17 blocks | Exact roots at 0 (blocks) | Smallest computed positive distance | Constant coefficient at \(X=2^{20}\) |
|---|---:|---:|---:|---:|
| \([x]\) | 6 | 0 | 0.436802 | 73,654 |
| \([x,x+2]\) | 10 | 0 | 0.158000 | 6,982 |
| \([x^2+1]\) | 7 | 0 | 0.215796 | 50,253 |
| CRT-4 | 16 | 1 | 0.031142 | 144 |
| CRT-6 | 23 | 10 | 0.022846 | 2 |
| CRT-10 | 35 | 17 | — | 0 |
| CRT-16 | 54 | 17 | — | 0 |

![Computed root distances to the segment; separate exact-zero lanes](distance.svg)

All 119 polynomials over \(X=2^4,\ldots,2^{20}\) have their complete integer coefficients recorded, and 2,252 independent distinct-factor comparisons pass. The positive distances are **numerical diagnostics**, not certified exhaustive complex root isolation. Two especially close real zeros are certified by exact rational Horner signs: CRT-4 at \(X=8192\) has a zero in \((-1/32,-1/33)\); CRT-6 at \(X=524288\) has a zero in \((-1/43,-1/44)\). Exact zero corners are certified by the constant coefficient itself. All observed positive real arguments are nonzero by coefficient positivity, independently of numerical roots.

Run `python3 zero_screen.py --max-power 20 --no-roots --output /tmp/exact.json` for standard-library exact checks, or install NumPy and mpmath and omit `--no-roots` (optionally add `--svg-output distance.svg`) to reproduce root diagnostics with high-precision candidate refinement. Floating residuals may differ by platform. The CRT-10/16 intervals partition the entire integer range \([16,2^{21})\); no simultaneous prime-power tuple occurs there, so any valid frozen threshold for either family must exceed \(2^{20}\). The family-specific \(X_0\) can be enormous: even the persistent CRT-10/16 zeros over this finite range do not refute the frozen assertion. Nor do the positive computed distances on the three smaller families establish it.

## 2. The disk alone: root product and a near-linear conditional count

Suppose \(Z_X\) has no zero in \(|z|<\delta\), with \(\delta>0\) independent of \(X\), as follows by taking \(t=0\) in the frozen hypothesis. Put \(D_X=\deg A_X\). Each root \(\rho\) has \(|\rho|\ge\delta\). Factoring the complex polynomial, including multiplicity, gives
\[
 X=A_X(1)\le a_0(1+\delta^{-1})^{D_X}. \tag{1}
\]
This also holds for a nonzero constant polynomial. No estimate on angles, simple roots, or roots along the rest of the interval was used. The abstract factor bound is sharp for \(A(z)=(1+z)^d\) and \(\delta=1\), so the arithmetic sublog degree control is indispensable to this route.

For each fixed positive irreducible integer polynomial of degree \(d\), \(2\le P(n)\le C_P X^d\) on the block for all large \(X\). If \(Y>0\) is an integer and \(K\ge2\) is an integer, the primes less than \(K\) contribute at most \(K\) distinct factors, while the product of the larger distinct primes divides \(Y\). Therefore
\[
 \omega(Y)\le K+\frac{\log Y}{\log K}.\tag{2}
\]
For any prescribed \(\eta>0\), first choose \(K\) large enough that the coefficient of \(\log X\) in the sum of (2), multiplied by \(\log(1+1/\delta)\), is below \(\eta/2\); then absorb the family-fixed constants by choosing \(X\) large enough. More explicitly, set \(L=\log(1+1/\delta)\), \(D=\sum d_i\), choose \(C_i\ge1\) such that \(P_i(n)\le C_i X^{d_i}\) throughout the block, and any integer \(K\ge2\) with \(\log K\ge2LD/\eta\). Then it suffices that \(X\) meet the conjecture's threshold, all positivity/height thresholds, and \(\log X\ge 2L(\#P_i K+\sum\log C_i/\log K)/\eta\). Consequently (1) yields
\[
 a_0\ge X^{1-\eta}\quad\text{for all sufficiently large integers }X.\tag{3}
\]
This is a conditional count on prime powers, not yet on primes. The factorization argument needs only a disk, not the entire tube. Fixed quantifier order is essential.

## 3. Stronger purely analytic disk bound (not a claimed Lean proof)

In fact a fixed disk gives a polylogarithmic rather than subpower loss by using average distinct-factor counts. For each primitive polynomial of degree \(d\), every prime \(p\le X\) has at most \(d\) roots modulo \(p\) and each residue occurs at most \(X/p+1\) times. The prime divisors above \(X\) contribute at most \(d+1\) per value, eventually. For \(X>1\), Euler's product at \(s=1+1/\log X\) and integral comparison for \(\zeta(s)\) give
\[
 \sum_{p\le X}p^{-1}\le e\sum_p p^{-s}\le e\log\zeta(s)\le e\log(1+\log X).
\]
Hence the block average \(\overline E\le A\log(1+\log X)+B\), with \(A=e\sum_i d_i\) and \(B=\sum_i(2d_i+1)\).

Let \(r=\min(\delta/2,1/2)>0\). On \(|z|<2r\), \(u(z)=-\log|Z_X(z)|\) is harmonic and nonnegative: the zero-free hypothesis ensures harmonicity, and \(|Z_X(z)|\le1\) follows from positive coefficients. Jensen at \(r\) gives \(Z_X(r)\ge r^{\overline E}\). On circles of radius \(\rho\in(r,2r)\), the Poisson kernel gives \(u(r)\ge(\rho-r)/(\rho+r)\,u(0)\). Letting \(\rho\uparrow2r\) yields
\[
 Z_X(0)\ge r^{3B}(1+\log X)^{-3A\log(1/r)}.\tag{4}
\]
In particular, even radius \(\delta_X\) with \(\log(1/\delta_X)\log\log X=o(\log X)\) suffices for (3), assuming \(0<\delta_X\le1\). The origin disk suffices for existence and these lower counts. By contrast, obtaining a pressure profile, cumulants at general fugacity, or analytic continuation across the whole real interval uses extra information beyond a disk; one must establish moment bounds/limits and justify continuation and differentiation, not infer them from Bateman–Horn alone.

## 4. Proper-power deletion: fixed degree does not require a deep Diophantine hypothesis

An elementary bound for a line \(P(n)=an+b\) with positive slope counts all integer powers \(u^j\le C X\), \(u\ge2,j\ge2\): there are \(O(X^{1/2}\log X)\), with each value having at most one preimage. For \(P(n)=n^2+1\), squares are impossible for \(n\ge1\) since \(n^2<n^2+1<(n+1)^2\). Every remaining proper prime power has exponent at least 3, and the count is \(O(X^{2/3}\log X)\). These bounds already suffice in (3).

For an arbitrary fixed degree \(d\ge2\), counting all squares up to \(C X^d\) gives no power saving. **That elementary counting failure is not a fundamental degree-three barrier.** The following interpolation argument is a fixed-polynomial specialization of the elementary determinant method.

For each fixed integer \(2\le j\le d\), let \(f(x)=P(x)^{1/j}\) for large positive real \(x\), and set \(k=\lfloor d/j\rfloor+1\). Since the leading coefficient is positive, factor the real root as
\[
 f(x)=a^{1/j}x^{d/j}U(1/x),\quad U(t)=[t^dP(1/t)/a]^{1/j},
\]
where \(U\) is analytic near 0 and \(U(0)=1\). Differentiating \(k\) times gives \(f^{(k)}(x)=O_{P,j}(X^{d/j-k})\) uniformly on \([X,2X]\). Put \(\alpha_j=(k-d/j)/(k(k+1))>0\) and split the integer block into intervals of width at most \(H=X^{\alpha_j}\).

If \(k+1\) distinct integer abscissas \(x_i\) in one such interval have integer ordinates \(y_i=f(x_i)\), the determinant with rows \((1,x_i,\ldots,x_i^{k-1},y_i)\) is an integer. It equals the Vandermonde product times the order-\(k\) divided difference of \(f\). The latter is \(f^{(k)}(\xi)/k!\) by polynomial interpolation and repeated Rolle's theorem. Thus the determinant's absolute value is
\[
 O_{P,j}(H^{k(k+1)/2} X^{d/j-k})=O_{P,j}(X^{-(k-d/j)/2})<1
\]
eventually, so it is zero. If the interval contains at least \(k\) points, interpolate any \(k\) of them by a polynomial \(Q\in\mathbb Q[x]\) of degree at most \(k-1\); every further point lies on its graph by the vanishing determinant. Then every abscissa is a root of \(P-Q^j\). By Gauss's lemma the primitive irreducible nonconstant \(P\) is irreducible over \(\mathbb Q\), so \(P-Q^j\not\equiv0\). Its degree is at most \(d\). At most \(d\) points per interval result, including intervals with fewer than \(k\) points.

Therefore this exponent contributes \(O_{P,j}(X^{1-\alpha_j})\) roots. For all exponents \(j>d\), \(u\le C'_P X^{d/(d+1)}\) and \(j\ll_P\log X\); each possible power has at most \(d\) preimages. Since \(k-d/j\ge1/j\ge1/d\) and \(k\le d\), one can take \(\kappa=1/[d^2(d+1)]\), obtaining
\[
 \#\{X\le n<2X:P(n)=u^j,\ u,j\ge2\}=O_P(X^{1-\kappa}\log X).\tag{5}
\]
For \(d=1\) the direct count works with \(\kappa=1/2\). This proof uses fixed coefficients. It does not supersede the stronger moving-height power-sieve estimate in locked Round XV; derivative constants here are family dependent.

Combine (3) with (5), choosing a smaller exponent loss than both the desired loss and the minimum power-saving parameter across the family. For every \(\eta>0\), all sufficiently large blocks then contain at least \(X^{1-\eta}\) simultaneous **actual primes**. Equivalently (4) gives at least one half of its displayed lower bound times \(X\), eventually. Thus in ordinary mathematics the conditional implication holds for the whole fixed-family Schinzel H, not merely degree 1 and Landau. Remove duplicates from a general positive-leading list: associates in \(\mathbb Z[x]\) differ by a sign and a positive leading coefficient forces the sign to be positive. No deeper Diophantine theorem is necessary for this fixed-family implication. The derivative/interpolation and Harnack arguments in this section are analytic proofs, not representations of imported Lean proof objects.

## 5. Kernel-checked scope and audit

The companion [PolyUFZTFImplications.lean](../../../lean4_challenge/NextRiemannChallenge/PolyUFZTFImplications.lean) has 50 new named theorem declarations. It proves exactly:

| Kernel theorem | Mathematical content |
|---|---|
| `zero_free_disk_polynomial_ratio`, `primeFactors_card_log_bound`, `primeExponent_sublog` | Equations (1) and (2), and the uniform sublogarithmic bound on the actual exponents. |
| `primeExponent_zero_iff`, `partitionPolynomial_eval_zero`, `polyUFZTF_powerCount_lower` | Exact identification of the constant coefficient with the native `IsPrimePow` count, and (3) for every sufficiently large integer X. |
| `properPowerCount_le`, `square_add_one_ne_square`, `familyCount_transfer` | An injective count of exceptional (prime base, exponent) pairs, exact square exclusion for n²+1, and finite union-bound deletion. |
| `positive_associated_eq`, `prime_family_dedup` | Positive-leading associates over the integers are equal; removing repeated forms preserves every relevant local condition. |
| `polyUFZTF_implies_dickson`, `polyUFZTF_implies_twin_primes`, `polyUFZTF_implies_landau_n2_plus_1` | The three requested genuine `Nat.Prime` implications with the frozen SchinzelH conventions. |
| `affine_family_bad_allX`, `landau_family_bad_allX`, `powerSaving_count_transfer` | Every sufficiently large interval: the power count is at most the prime count plus \(X^{3/4}\), and a fixed power-saving deletion preserves every near-linear exponent. |
| `affine_family_primeCount_toNat_lower`, `polyUFZTF_landau_primeCount_lower` | For every η>0, every sufficiently large X: at least \(X^{1-\eta}\) genuine prime tuples in *every* admissible affine family (duplicates included; actual `Int.toNat` values) and in the singleton Landau family. |
| `external_landau_count_countermodel`, `external_landau_count_exceeds_square_root` | 16 distinct genuine primes represented as two squares with both coordinates ≥2 and unequal, each ≤200, exceeding the claimed square-root count. This refutes an external proof lemma, not Landau's conjecture. |

For explicit finite deletion certificates, put \(X=2^{12m}\). If the positive affine value has coefficient bound \(|a|+|b|\le2^m\), it is less than \(2^{13m+1}\) on the block, and the number of improper values is bounded by \(2^{7m+1}(13m+1)\). For \(n^2+1\) it is bounded by \(2^{8m+1}(24m+2)\). The kernel verifies that for \(m\ge16\) both the latter bound, and the sum of the former bounds for at most \(2^m\) forms, are strictly less than \(2^{9m}=X^{3/4}\). The conditional count at η=1/4 therefore cannot be exhausted by proper powers.

For the all-integer-X version set \(m=\lfloor\log_{2^{12}}X\rfloor\); \(2^{12m}\le X<2^{12(m+1)}\). The verified upper bounds become \(2^{7m+7}(13m+13)\) per affine form and \(2^{8m+9}(24m+26)\) for Landau. For \(m\ge20\), the inequalities \(2^7(13m+13)\le2^m\) and \(2^9(24m+26)\le2^m\) are proved by induction with an exact base case. The family coefficient and length bounds hold once \(m\) exceeds a finite family-dependent threshold. In particular the Landau deletion bound holds for all \(X\ge2^{240}\) (conservative, not asserted sharp). This is a deletion threshold only: the original zero-free hypothesis does not specify an effective \(X_0\). The full all-X near-linear count follows by applying the quantitative count before deletion with a smaller exponent loss.

**Boundary of formalization:** equations (4) and (5) and the consequent all-degree Schinzel H implication are fully stated ordinary analytic arguments in this report, not kernel-verified beyond the generic transfer theorem. No unproved lemma about high-degree perfect-power counting has been asserted in Lean. The requested affine, twin, and Landau statements, including the quantitative affine and Landau counts, do compile from the exact frozen hypothesis. The remaining open problem is the truth/falsehood of the frozen fixed-family diagonal zero-free assertion itself. This companion does not import a classical prime-conjecture proof.

See the primary-source priority audit (`firewall.md`), the finite screen outputs, and the verbatim build and axiom-check logs (`verification.txt`). The four frozen core/QuantumPCP modules and all Round I–LXI files must remain byte-identical. The conditional results only quantify over a hypothesized PolyUFZTF; they neither construct its proof nor certify that the hypothesis is true.
