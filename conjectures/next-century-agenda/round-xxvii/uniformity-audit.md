# The BV boundary, prime-square current and ramified factors

**Phase 2, Mission 2.** No contradiction to the precise fixed-order, fixed-level affine law was found. The following limits are important: tests in arbitrarily short intervals are permitted but the error still uses the ambient X; all actual local Euler roots are bounded *conditionally*; deterministic square currents are not by themselves a lower bound for signed total error.

## 1. Uniformity at each interval width

Fix all constants of Phase 1. For I=(u,u+H] contained in the macroscopic positivity window, approximate its normalized indicator by smooth functions with sup norm≤1 and total variation≤2, choosing transitions tending to zero and endpoint convention matching the integers. Passing to the limit in the finite sum and integral gives

    Σ_{n∈I, distinct sites} ψ(n) Π bπ_i(L_i(n)) = H μ_{L,π}(ψ)+O(X^{1/2+ε}).

Endpoints on the positivity boundary can be approached from within; at most finitely many endpoint values, once local-root bounds below are established, cost O(log^k X). Thus this implies relative asymptotics at nonzero uniformly bounded-below residue when H≥X^{1/2+η}, with ε<η. It implies no such assertion at H=1, H=(log X)^A or H=X^θ for θ≤1/2. For H polylogarithmic, even the trivial bound O(H log^k X) after local-root boundedness is smaller than the proposed absolute error. A one-point test still has the distinct high-moment implication described below, but not a relative prime-counting theorem at H=1.

[Maier 1985](https://doi.org/10.1307/mmj/1029003189) gives relative prime irregularities in polylogarithmic windows, which this bound permits. [Friedlander–Granville 1989](https://annals.math.princeton.edu/1989/129-2/p04) concerns growing moduli and aggregated errors; q remains fixed in AMCA, and slopes and all marks are fixed or bounded. The modern [small-scale linear-pattern irregularities](https://doi.org/10.1112/jlms.13001) likewise concern windows/moduli beyond this relative-error range. Even the conjectural Goldston–Montgomery variance of ψ(x+H)−ψ(x)−H, of order H log(X/H) per start (see [Montgomery–Soundararajan](https://arxiv.org/abs/math/0409258)), has root-mean-square size O(√(H log X)), ≤O(√X log^{1/2}X). It does not contradict a uniform O(X^{1/2+ε}) bound. A variance estimate is not by itself a maximal bound; no assertion that these results prove AMCA is made. Union bounds over O(X^k) arrays are valid for the independent synthetic process of Phase 1, but are not arithmetic proofs of this uniform rate. A genuine counterexample at H≫X^{1/2+η} or a super-square-root rare maximum remains a decisive threat.

## 2. Determinants, primorial shifts and exact collisions

For pairwise nonproportional L_i define Δ=Π_i |a_i| Π_{i<j}|a_i b_j−a_j b_i|. It is a nonzero integer ≤C X^{k(k−1)/2}. Good primes not dividing Δ have distinct roots. If L is admissible, S_L≥c_k>0 from the finite small-prime minima and the convergent good-prime tail. For p>2k dividing Δ the ratio of local factors to the generic factor is ≤(1−k/p)^−1. Splitting at Y=(log X)^2, Mertens and the product bound give

    Σ_{p|Δ} 1/p ≤ log log Y+O(1)+log Δ/(Y log Y).

Hence S_L≪_{A,B,k}(log log(3X))^k. For fixed q and an allowed complete residue class, μ_L([c]_q)≥c_{k,q}>0: local probabilities at each p^e|q are 1/[p^{e−1}(p−ν_p)] for surviving classes, and the total mass has the uniform positive lower bound. If a form is identically zero mod p dividing its bounded slope, its only contributing prime-power base is that p; the macroscopic interval then contains O(1) powers of p. With bounded marks, their total is harmless compared to √X. This also handles incompatible cylinders after prime-power deletion.

For primorial h=Π_{p≤Y}p with Y∼c log X (small fixed c), h≤BX, the exact twin factor is

    S(h)=2 C₂ Π_{2<p≤Y}(p−1)/(p−2) ∼ e^γ log Y,
    C₂=Π_{p>2}(1−1/(p−1)^2).

Indeed this is 2Π_{2<p≤Y}(1−1/p)^−1 Π_{p>Y}(1−1/(p−1)^2). Mertens gives the displayed growth, fully absorbed by the CRT residue. Small nonzero determinants are still integers and produce no extra bad primes beyond their divisors. Exact repeats are genuinely different: ΣΛ(n)^2∼X log X, by the PNT and partial summation, incompatible with a finite simple prime-density residue. This is why structural repetition and exact coincidence are removed in the formulated law.

## 3. Ramification and conditional marked prime-power deletion

Repeat Phase-1 §7 at an arbitrary finite prime p with r_p>0. If M=max|α_j|>1, simultaneously return the maximal-radius phases to a neighborhood of 1 along infinitely many m and choose any k distinct fixed return offsets v_i. Then |bπ(p^{m+v_i})|≥cM^m on that subsequence. Set X=p^m, L_i(n)=n−X+p^{m+v_i}, use the fixed-BV one-point bump and residue zero; all parameters including B and k fixed. The conclusion M^{km}≪X^{1/2+ε} contradicts arbitrarily large fixed k. This proof refers only to roots of the actual Euler factor and works at ramified primes, where r_p can be zero (then no assertion is needed). Thus **every actual standard Euler-factor root has modulus ≤1 under AMCA**, not just unramified roots. At unramified places the unitary central character forces equality. At ramified places this is not full local temperedness, since inertia-invisible constituents can have trivial standard factors. E.g. a complementary pair of higher-degree supercuspidal blocks can be invisible to all character twists. In ranks 2 and 3 there is a further consequence using the classical generic unitary dual description: a non-tempered complementary pair has to be induced from GL1 unitary characters |.|^{±t}, t>0, since a degree ≥2 block and its complementary partner require total dimension≥4. A global finite-order Dirichlet twist can cancel the unit character of the exceptional GL1 block at p (a smooth unit character factors through a finite quotient of Z_p^×). The twist is cuspidal and lies in the alphabet. Its local standard root then has modulus p^t>1, a contradiction. So full finite-place temperedness follows for GL2/GL3 with this classical input; no full higher-rank ramified statement is claimed.

Now, and only now, for every mark use |bπ(p^m)|≤rπ log p. Along an interval of H integers a given affine slot takes values in [δX,CX] in an interval length≤AH. For integer m≥2 the number of potential mth powers in that interval is at most 1+C H X^{1/m−1}/m by the mean-value theorem; m≤log₂(CX). Summation gives O(log X+H/√X), since the m≥3 sum is O(X^{-2/3}log X). Each value has at most one preimage. Thus deleting ALL terms having any proper prime power costs at most

    C (log X)^k (log X+H/√X)

in the unnormalized current, uniformly. A finite list of bad bases costs O(log^{k+1}X), exact collision at most O(k² log^k X). At H∼X these are O_ε(X^{1/2+ε}) and are already on the conjectured error scale. This solves the logical order of the marked Goldbach / prime-tuple deductions: first prove conditional root bounds from the original full prime-power axiom; then remove the powers. For Δ, E11 and finite-image theta forms the boundedness is already unconditional. The procedure does not assume generalized RP as an additional hypothesis.

## 4. Prime-square secondary term and its exact sign

Let π self-dual unitary cuspidal GL_r and assume unramified RP for this paragraph. At good p, write A_p for the local Satake matrix. The identity tr(A_p²)=tr(Sym² A_p)−tr(Λ² A_p) follows by summing products α_iα_j: the off-diagonal terms cancel and diagonal terms survive. Let m_+ and m_- be pole orders at s=1 of the incomplete symmetric and exterior square L-functions, respectively. Their product is the incomplete Rankin–Selberg L(s,π×π), with a single simple pole at 1. The classical meromorphic continuation and nonvanishing on Re s=1 of these square L-functions (Shahidi, [1997](https://authors.library.caltech.edu/records/m4va1-42140), Theorems in §2–3; the untwisted case also classical), and the usual Rankin–Selberg boundary pole classification give m_++m_-=1, m_±∈{0,1}; no poles away from 1 on that line for the self-dual case. The latter follows because the Rankin–Selberg pole at 1+it requires a norm self-twist, impossible for t≠0 by central characters, and the two factors are nonzero there. These are established external classical theorems, not assumed symmetric-square or exterior-square automorphy.

Here is the analytic prime-number-theorem deduction, to make the use of RP explicit. All good local roots of each square factor have modulus one, so coefficients of its negative logarithmic derivative at p^e are real (self-duality) and bounded by dim(Sym² or Λ²) log p. For sufficiently large fixed C, adding C(−ζ'/ζ) makes every coefficient nonnegative, including at the finitely omitted bad bases. The resulting Dirichlet series, after subtracting (C+m_±)/(s−1), has holomorphic boundary on Re s=1; Wiener–Ikehara yields partial sums ∼(C+m_±)Y. Subtract C times the ordinary PNT and discard proper powers using O(√Y log²Y). This proves

    Σ_{p≤Y,good} log p tr(A_p²) = (m_+−m_-)Y+o(Y).

By partial summation with t=p/√X and any nonnegative fixed smooth φ not identically zero, the good-prime-square contribution is therefore

    S₂(X,φ) = Σ_p log p tr(A_p²) φ(p²/X)
             = (m_+−m_-)√X ∫₀∞ φ(t²)dt + o(√X).

In the original normalized current this is a nonzero Θ(X^{-1/2}) contribution. Finitely many bad bases, if bounded, are negligible; with a fixed unbounded bad factor there is at most one square per base and eventually none in the window. Higher powers contribute O(X^{1/3}polylog X) when good and bad local factors are bounded. The sign convention using zero-positive vanishing orders is ord₁ L(Λ²)−ord₁ L(Sym²)=m_+−m_-. For non-CM holomorphic GL2 with trivial central character (including Δ and E11), this holds unconditionally by Deligne and symmetric-square cuspidality (Gelbart–Jacquet) or by the proven Sato–Tate theorem: tr(A_p²)=λ(p)^2−2, average −1. For the standard S3 character the square-traces are 2,2,−1 on identity, transpositions and 3-cycles, of densities 1/6,3/6,2/6, giving +1 unconditionally by Chebotarev. Trivial and quadratic Dirichlet marks give +1; characters with χ² nonprincipal give zero by PNT in progressions. A general non-self-dual mark need not have a nonzero square mean. This gives a precise part of the secondary current, not an assertion that all product configurations have the same square mean.

## 5. True sharpness of the total √X scale and the square-cancellation distinction

The square component alone cannot refute a total o(√X) bound for a signed current: prime contributions could cancel it. A stronger, unconditional global obstruction is available already for the trivial one-site mark. Choose a nonreal zeta zero ρ=1/2+iγ (existence classically by Hardy) and a nonnegative smooth φ supported in a sufficiently narrow interval around t=1 that Mφ(ρ)=∫φ(t)t^{ρ−1}dt≠0 (the phase stays in a half-plane). Define Eφ(X)=Σ_n Λ(n)φ(n/X)−X∫φ. For Re s>1 Tonelli/absolute convergence and substitution t=n/X give

    ∫₁∞ Eφ(X) X^{-s−1}dX
        = Mφ(s)(−ζ'/ζ)(s)−(∫φ)/(s−1)+an entire correction.

The correction is the finitely supported X<1 portion of the sum: since n≥2 and φ has bounded support, it vanishes for X sufficiently small and only finitely many n occur. If Eφ(X)=o(√X), the left side is holomorphic Re s>1/2. Moreover multiply its value at s=ρ+u by u>0 and let u↓0. Split the integral at a large fixed R where |Eφ(X)|≤η√X thereafter. The compact part tends to zero and the tail ≤η u∫_R∞X^{-u−1}dX≤η. Hence the limit is zero. But the right side has at ρ a simple pole of residue −mult(ρ)Mφ(ρ)≠0; analytic continuation from Re s>1 gives a contradiction along this radial line (if a pole to the right existed, holomorphy already contradicts it). Consequently for this fixed φ the error cannot be o(√X). Subtracting a deterministic c√X from Eφ changes the transform only by c/(s−1/2), analytic at nonreal ρ, and does not change this conclusion. In particular removing the square term is **necessary to isolate a prime-only current** but insufficient for o(X^{-1/2}) total error: spectral oscillations at nonreal zeros persist. No log-free O(√X) claim is established by this argument. The proposed ε loss is consistent with both obstructions.

## 6. Unconditional growing-level obstruction

A stronger total-variation law with q growing as X is false, already for trivial L=n. Take nonnegative φ supported in (1,2), choose a prime q between 2X and 4X by Bertrand, and ψ equal to the indicator of the residue classes mod q occupied by the primes in [X,2X]. Because reduction is injective on the support, the actual unnormalized current is at least Σ_p log p φ(p/X)∼X∫φ (indeed exactly this aside from other selected collisions impossible there). The CRT mass μ_L(ψ)=#selected/(q−1)=O(1/log X), so the expected sum is O(X/log X). Difference is Ω(X). All norms are uniformly bounded. Thus no unrestricted adelic total-variation convergence at growing modulus is possible; the fixed-level/cylinder topology is indispensable, not cosmetic. This bound is logically separate from classic Friedlander–Granville aggregate irregularities and does not refute the fixed-level conjecture.

**Verdict:** no actual counterexample to the stated affine AMCA from these mechanisms; stronger growing-level and o(√X) laws fail. Sharp prime-power deletion is now justified for every actual standard mark conditionally, ramified scope precisely separated, and phase 3 should study the genuine mixed correlations rather than erase the square-root boundary or silently allow growing conductors/orders.
