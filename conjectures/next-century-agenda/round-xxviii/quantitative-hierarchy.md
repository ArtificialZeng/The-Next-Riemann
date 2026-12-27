# AMCA-Q: conductor-sensitive hierarchy and a power-saving mixed Sato–Tate theorem

**Optional quantitative hypotheses, not modifications to core AMCA.** The original fixed-mark, fixed-level law has constants allowed to depend arbitrarily on marks, level, order and geometry. This note identifies a separate set of sufficient quantitative bounds and proves their precise consequences, including unconditional restrictions on any such refinement. Neither bound is established for actual integer mixed correlations.

## 1. Two possible bounds and what each would mean

Let Q(π)≥1 be the usual standard analytic conductor at height 0, including finite conductor and archimedean factors, in unitary normalization. Put r_i=rank π_i (r=1 for rank-one), q the cylinder level, and N(φ)=||φ||∞+||φ'||₁. For fixed k and geometry A,B,δ,D, define a hierarchy of optional versions of the same error estimate:

    (Q-cond) |C_X−R| ≤ C_ε X^(−1/2+ε) q^a Π_i (2+r_i+Q(π_i))^b N(φ),
    (Q-log)  |C_X−R| ≤ C_ε X^(−1/2+ε) q^a Π_i (2+r_i+log Q(π_i))^b N(φ).

Here a,b≥0 are specified fixed exponents (may depend on k and chosen geometry, not on X, individual marks, q). Use only admissible tests and positive arguments as in core, and levels q≤X^ϑ for a *specified* ϑ; constants can depend on ϑ. One may impose additional ranges of allowed conductors and ranks. When using the strong Q-log version for symmetric powers below, require its applicability to all Sym^m of the **fixed underlying forms** with m up to the eventually chosen cutoff. These hypotheses are intentionally optional design targets: Q-log is substantially stronger than Q-cond; neither follows from core AMCA and no unproved degree uniformity is silently assumed. For a smaller family, a direct bound C_m≲(1+max m_i)^d is sufficient instead. Level must incur the q^a cost and not grow unchecked; §4 gives precise barriers.

For fixed non-CM holomorphic forms f_i, Newton–Thorne makes every symmetric power an allowed cuspidal mark. Its analytic conductor typically grows exponentially with degree, not polynomially. More precisely

    log Q(Sym^m f) ≪_f (m+1) log(m+2).

Proof of upper bound: at each fixed ramified prime the Weil–Deligne parameter of f becomes trivial on each sufficiently deep ramification subgroup of inertia, and its symmetric powers are trivial on the same subgroups. The Artin conductor is a finite weighted sum/integral of codimensions of invariant subspaces; each codimension is at most m+1, with the largest ramification break bounded by that of the fixed parameter (the monodromy N term adds at most m+1). The finite conductor exponent is therefore O_f(m+1) at those finitely many primes and zero elsewhere. At infinity the weights of the symmetric power are sums of m of the two fixed weights, and the dimensions total m+1; the corresponding shifts have size O_f(m+1), giving the stated logarithmic bound. This uses the established local symmetric-power parameters, not an assumption that all conductor factors are equal.

Consequently Q-cond with b>0 by itself gives at best exponential-in-m constants and does NOT imply a fixed power of X discrepancy. For instance the available bound from it on fixed f is exp(O(m log m)), so M≈c log X/loglog X gives only an inverse-logarithmic truncation error (unless additional conductor estimates are better). Q-log or a directly polynomial-in-m hypothesis is the correct sufficient strengthening for a power-saving conclusion.

## 2. Carrying growing symmetric powers and cylinders through prime-power deletion

Fix f_1,…,f_k as in Phase 2, the positive scale test φ, and let 1≤M, all m_i≤M. Use a single compatible residue class modulo q, or any compatible union of such classes (at least one). Enlarge the level by the fixed bad/determinant conductor set of the underlying forms (including local symmetric powers, whose bad bases are contained in this fixed set), costing a bounded factor. The coefficient norm of the phase-corrected cylinder is ≤1. Its nonzero unmarked μ_L mass is at least c_k/q: at each p^e dividing q, the allowed individual-class probability under normalized W_p is 1/[p^{e−1}(p−ν_p)]≥p^{-e}. The uniform admissible singular-series lower bound from Phase 2 gives the factor c_k. This is valid for one class or union, even if q grows. The denominator is therefore at least c X/(q log^k X) provided the Q error and proper-power deletion are smaller than X/q; the conditions below ensure this explicitly.

Use φ_{X,L}=φ Π log X/log L_i. Its norm is uniformly bounded in degree, q and geometry. At good p, Deligne yields |tr Sym^{m_i}(A_p^e)|≤m_i+1 for any e. Thus deletion of terms with any proper power costs O((M+1)^k √X log^{k+1}X) in the unnormalized current, uniformly q. At bad bases the extended cylinder excludes powers, and exact collisions cost O((M+1)^k log^k X) after the same bound on good factors. Division of each error by (log X)^k and the prime-only normalization costs a factor q/X in the normalized **marked moments**. For all m≠0 with m_i≤M, under Q-log the consequence is

    |ν̂_m| ≪_ε X^(−1/2+ε) q^(a+1) (M+1)^d (log(M+2))^{bk},
    d=max(bk,k).

Indeed the Q-log complexity product ≤C_f (M+1)^{bk}(log(M+2))^{bk} by §1, and the power deletion introduces (M+1)^k, absorbed by d, log X by ε. If b=0 this displays the prime-power loss explicitly. For the unmarked denominator, take m_i=0 so there is no M loss: its relative error is O(X^(−1/2+ε) q^(a+1)). Therefore for q≤X^ϑ with ϑ(a+1)<1/2 and sufficiently small fixed ε the denominator lower bound just used holds uniformly for all compatible residue classes. For a fixed q and the original core, this reduces to the earlier fixed-m moment theorem; for growing q without any uniform estimate it does not apply.

## 3. Explicit power-saving discrepancy lemma

The product Selberg bracketing from Round XXVII proves for every integer M≥3 and any probability ν on the angle cube

    D_rect(ν,μ_ST^k) ≤ C_k/(M+1) + C'_k Σ_{0≤m_i≤M, m≠0}|ν̂_m|/Π_i(m_i+1),
    C_k=12 k 2^{k−1}, C'_k=(1+2k)12^k.

This is the classical one-dimensional Beurling–Selberg construction with even extension and the conversion from cos(jθ) to U_j, then product upper/lower bracketing; it does not require the empirical measure itself to be absolutely continuous. The sum of reciprocal weights is at most (1+log(M+1))^k. Consequently for Q-log as just defined, with ϑ(a+1)<1/2,

    D_rect ≪ 1/M + X^(−η+ε) (M+1)^d (log(M+2))^{(b+1)k},
    η=1/2−(a+1)ϑ >0.

Set M=⌊X^{η/(d+1)}⌋ (enlarge to 3 for small X). Both polynomial terms then have exponent −η/(d+1) before the ε/log loss. For any ε'>0 choose ε<ε'/2 and absorb the fixed log power, yielding for sufficiently large X

    D_rect = O_{ε'}(X^(−η/(d+1)+ε')).

In particular explicit positive saving δ_k=η/[2(d+1)] works. For q fixed set ϑ=0, giving δ_k=1/[4(d+1)]. If the hypothesis is directly a polynomial bound on all fixed-m constants in the prime-only moment statement, use that polynomial exponent for d; if asserted only before prime-power deletion include the degree loss k. In either case no additional uniformity is obtained from core AMCA itself. Sign-pattern discrepancies follow by applying rectangles with intervals split at π/2 and bounding zero-trace mass by their closed neighborhoods via the same discrepancy (then shrinking to π/2, whose Haar mass is zero). The result remains conditional on the quantitative strengthening for the chosen M range. It provides an explicit conductor/degree-sensitive program rather than a hidden choice M=X^η in the core law.

## 4. Two rigorous moving-complexity obstructions

### (i) Cylinder level obstruction improves the q∼X example

Let L=n, φ≥0 nonzero smooth supported in [1,2], and consider any prime q=q_X with q≫X/log X as X→∞ (in particular q∼X). Choose ψ to be 1 on the nonzero classes occupied by primes p∈[X,2X], excluding p=q, and 0 elsewhere. Then ψ(n)=1 at all those primes, so the actual unnormalized current is at least Σ_{X≤p≤2X} log p φ(p/X)−O(log X)∼X∫φ by PNT. Its CRT mass is at most π(2X)/(q−1)=o(1) when q/(X/log X)→∞, hence the predicted main is o(X). This does not require reduction injective, so it strengthens the Phase 2 selection argument to all such levels. Test norms remain O(1). Thus no uniformly vanishing normalized error for arbitrary cylinder functions in this range is possible. If one tried to extend a bound X^(−1/2+ε)q^a to q∼X, a<1/2 necessarily fails (take ε small); the restricted range in §2 avoids the contradiction. A q-uniform total-variation theorem is not a sensible interpretation of an adelic weak law. Even q well below X could require stronger constraints: this obstruction sets a necessary boundary, not a proof of feasibility below it.

### (ii) An independent conductor obstruction, already for GL1

For each integer X≥2, put P_X=4 Π_{p≤2X}p, and D_X=P_X²+1. Since P_X²<D_X<(P_X+1)², D_X is not a square. Let d_X>1 be its squarefree part; D_X=d_X t² with odd t and d_X≡1 mod8. Thus d_X is a positive fundamental discriminant, and χ_X=(d_X/·) is a nonprincipal primitive quadratic Dirichlet character of conductor d_X. For every prime p≤2X, D_X≡1 mod p, so p∤D_X and (d_X/p)=1 (for p=2, d_X≡1 mod8 gives the same). Hence χ_X(n)=1 for every prime power n≤2X. Also log d_X≤log D_X=O(X) by Chebyshev's bound on the prime logarithm sum. Take q=1, L=n and fixed φ supported in (1,2). All actual marked coefficients b_{χ_X}(n) on the support equal Λ(n). By PNT the normalized current tends to ∫φ>0. Its proposed rank-one residue is zero, since μ_L is normalized unit Haar locally and χ_X is nonprincipal. Thus if a Q-log bound held uniformly for all conductors with exponent b<1/2, its right-hand side would be O(X^{b−1/2+ε})→0, contradiction. The constructed d_X need not have comparable lower size, because only its upper bound is used. This unconditional family shows that even the *logarithm* of conductor cannot enter a universally small polynomial error exponent. It does not refute Q-log restricted to fixed underlying cuspidal forms and symmetric powers, nor any core fixed-character bound. A universal all-conductor version would need at least b≥1/2, or a more restrictive conductor range or complexity measure.

## 5. Beyond the power-saving lemma

Analytic-conductor and degree growth are separate mathematical axes. The conditional four-pillar architecture yields the fixed-level and fixed-degree law; the quantitative extension would permit sampling higher symmetric representations, character dimensions and varying residue levels simultaneously. Future possible transfer to subconvexity or BSD requires additional identified periods or central-value transforms; neither follows from the present hypotheses. The two unconditional counterexamples prevent framing a future proof as a uniform norm bound over all conductor/cylinder complexity. The ultimate useful hierarchy should map the admissible joint range of conductor, test degree and modulus, and the correct stronger norm at each boundary. No such generally optimal hierarchy is proved here.
