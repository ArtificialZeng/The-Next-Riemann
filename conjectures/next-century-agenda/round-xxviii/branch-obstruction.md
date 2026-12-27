# Universal branch obstruction for extending GLGA to bounded automorphic-trace weights

**Phase 3, Deliverable 1.** There is an unconditional necessary harmonic-integrality theorem for any bounded complex multiplicative weight in a GLGA-style extension. It excludes every genuinely nondegenerate nonnegative affine cusp-trace encoding under the stated trace hypotheses, including all tempered holomorphic GL2 and all nontrivial finite-image irreducible marks. A signed zero-offset encoding requires a different verdict: the central branch is real but outside the GLGA half-plane. The following proofs deliberately distinguish these two cases. No proof of arithmetic logical independence of AMCA is claimed.

## 1. Universal integrality theorem (no automorphy hypothesis)

Let g be multiplicative, g(1)=1 and |g(n)|≤1. For Re z>1, let F_g(z)=Σ g(n)n^{-z}. Use U_sg(n)=Σ_{d|n}(g*μ)(d)d^{-s} as in [Zhang–Zeng–Wang, arXiv:2612.24952v2, Appendix A](https://arxiv.org/html/2612.24952v2). Suppose the proposed extension to this fixed weight holds on f=T, for every fixed real s>0:

    Σ_{n≤X} U_sg(n) = X H_g(s)+O_{s,g,ε}(X^{1/2+ε}).       (E)

The Haar mean by absolutely convergent convolution is H_g(s)=F_g(1+s)/ζ(1+s). The source's actual GLGA requires common prime value in {−1,0,1}; (E) is a proposed *enlargement*, not a claim about their restricted conjecture.

**Theorem 1.** (E) implies R_g=F_g/ζ extends holomorphically to Re z>1/2, and necessarily

    Σ_{p≤x} g(p)/p = μ log log x+O_g(1),   μ∈{−1,0,1}.       (1)

No existence of a harmonic prime mean needs to be assumed.

Proof. Absolute Dirichlet convolution gives D_s(w)=Σ U_sg(n)n^{-w}=ζ(w)R_g(w+s) initially Re w>1. Partial summation of (E) continues D_s meromorphically to Re w>1/2 with only a possible simple pole at w=1. For each fixed s>0, the quotient D_s(z−s)/ζ(z−s) is meromorphic on Re z>1/2+s and agrees with R_g on the initial half-plane. These quotients agree on overlaps by the identity theorem. At any z₀ with Re z₀>1/2 choose small s>0 with Re(z₀−s)>1/2, z₀−s≠1, ζ(z₀−s)≠0; the excluded values of s are discrete. This quotient is holomorphic near z₀. Hence R_g is holomorphic on the union Re z>1/2.

Write k≥0 for its vanishing order at z=1. F_g(1+η)∼cη^{k−1}, c≠0. For p≥3 the local factor Σ_{m≥0}g(p^m)p^{-m} is nonzero because the tail has modulus≤1/(p−1)<1. At p=2, vanishing occurs only if g(2^m)=−1 for *every* m≥1 (equality in the triangle inequality and direction). In that case the factor is (1−2^{1−z})/(1−2^{-z}), simple zero at 1. Put e=1 in this exceptional case, 0 otherwise. Take continuous logs along the positive real approach η↓0. Removing p=2, the terms of order≥2 in local logarithms converge absolutely and uniformly by Σp^{-2}; the finite local factor contributes e log η+O(1). Since log F_g=(k−1)logη+O(1) (up to a fixed branch constant),

    Σ_p g(p)p^{-1−η}=(1+e−k)log(1/η)+O_g(1).

With x=exp(1/η), bounded |g(p)| gives sharp-vs-smoothed difference O(1): for p≤x use 1−p^{-η}≤η log p and Σ_{p≤x}(log p)/p≪log x; for the tail p>x use summation by parts and π(t)≪t/log t, giving O(∫₁∞e^{-t}/t dt+1). Thus (1) holds with integer μ=1+e−k. Finally |Σg(p)/p|≤Σ1/p=loglog x+O(1) implies |μ|≤1. ∎

This generalizes the necessary constant-prime restriction in the source Proposition A.8 to arbitrary bounded prime distributions, including oscillating or complex weights and local higher-power choices. It is not a sufficient condition for (E).

## 2. First-order branch factor near 1 for arbitrary rank, without RP

For distinct unitary cuspidal π_i of rank≥2 let λ_i(p)=tr A_{i,p} at unramified p. Suppose g completely multiplicative (or bounded multiplicative for the local statement near 1) has good prime values

    g(p)=c₀+Σ_i c_i λ_i(p),    |g(p)|≤1.                 (2)

At bad primes keep any bounded factors. The classical standard L-function is holomorphic nonzero at 1. We do not assume the standard roots have modulus one for this paragraph. In fact higher-power standard logarithmic Euler corrections are normally summable for Re z>3/4: for any δ>0, absolute convergence and positivity of the good Rankin–Selberg logarithmic Euler product on Re z>1 give

    Σ_{p,m≥2} |tr A_{i,p}^m|² / (m p^{m(1+δ)}) <∞.

The contragredient local eigenvalue multiset is the complex conjugate multiset by unitarity, so these coefficients are exact squared moduli. For σ>3/4 choose δ such that 2σ−1−δ>1/2. Cauchy–Schwarz bounds the higher-power standard log sum by the square root of the displayed sum times the square root of Σ_{p,m≥2}1/(m p^{m(2σ−1−δ)}), finite. On compact subregions the same estimate gives normal convergence. Thus comparison of first-order good Euler coefficients, using the bounded g higher-power log sum near 1, proves

    F_g(z)=ζ(z)^{c₀} Π_i L(z,π_i)^{c_i} H(z)           (3)

locally near 1 with branches agreeing on the initial half-plane. The correction H is holomorphic and nonzero there apart from an integer-order possible finite Euler-factor zero (as in Theorem 1); for completely multiplicative g there is no such zero. One may use incomplete standard L-functions after deleting finitely many local factors: these are nonzero and finite near 1 by the classical unitary local bounds. Formula (3) proves that a noninteger c₀ gives a fractional/algebraic (if c₀ rational) or infinite-monodromy (if irrational or complex) branch point of F_g/ζ at 1, with exponent 1−c₀ plus an integer. In D_s(w) the point is w₀=1−s for 0<s<1/2. ζ(w₀)≠0 by the real alternating eta expansion, so the branch persists and contradicts (E) even for this one fixed s. It is a **local obstruction** to meromorphic continuation across that point, not a claimed natural boundary on the entire vertical line.

### Strict interior of the nonnegative offset

State the nondegeneracy needed precisely. Suppose a bounded trace combination h(p)=Σ_i c_i λ_i(p) has zero harmonic mean and positive harmonic second moment, e.g.

    (loglog x)^{-1} Σ_{p≤x}|h(p)|²/p → V>0.

A positive limsup of the normalized second moment suffices. For literal single trace c₁≠0 and a nonconstant limiting prime distribution of mean zero this condition holds; merely saying a sequence is nonconstant at some primes or on a sparse set would not suffice. The standard L nonvanishing at 1 and §2's higher-power estimate give Σ_{p≤x} h(p)/p=O(1) for bounded h (apply the same Abel-to-sharp comparison in Theorem 1 to the combination). Under unramified RP for finitely many pairwise inequivalent π_i, the classical standard and Rankin–Selberg pole/nonvanishing results in fact give

    Σ_{p≤x} λ_i(p)overline{λ_j(p)}/p = 1_{i=j} loglog x+O(1),

because all higher powers are absolutely summable at 1 under RP, and the Abel-to-sharp comparison applies to bounded traces. Hence V=Σ|c_i|²>0. This includes holomorphic non-CM and CM, and finite-image standard irreps for which the trace model is automorphic (or use elementary Chebotarev directly for a finite-image Artin character). One may replace RP by the explicit positive harmonic variance hypothesis, with the same conclusion for all ranks. If the user-supplied mean/nondegeneracy is stated in natural prime density rather than harmonic, boundedness and partial summation transfer a nondegenerate limiting distribution to harmonic density. Unconditional positive trace variance for every general untempered higher-rank cusp representation is not assumed here. [Jiang, arXiv:2507.20653v2, revised 2 Nov 2026](https://arxiv.org/abs/2507.20653v2) claims all-rank Hypothesis H and stronger Selberg orthogonality estimates; if accepted its results supply this variance in the general higher-rank case. We do not use that recent preprint as a load-bearing theorem without independent verification.

For 0≤g(p)=c₀+h(p)≤1, harmonic averaging gives c₀∈[0,1] real. If c₀=0, inequality g²≤g forces zero harmonic second moment, contradiction. If c₀=1 apply the same to 1−g. Thus 0<c₀<1 strictly, so (3) gives the promised obstruction for **every** encoding satisfying these hypotheses, not just S3. For complex disk-valued weights |g|≤1, harmonic mean gives |c₀|≤1. If |c₀|=1, |g−c₀|²≤2(1−Re(overline{c₀}g)), forcing zero variance. Hence |c₀|<1; Theorem 1 rules out any nonzero offset in that disk. Zero offset is not excluded by this theorem. For genuinely complex traces one may take g=1/2+Re λ/(2r) under RP; view Re λ as the average of π and contragredient traces, combining equal representations first; the variance is positive by the orthogonality statement. This covers the natural nonnegative real encoding as well as (2).

## 3. Signed trace encoding: precise conditional implication, not a universal refutation

Suppose π is unramified tempered. Take 0<|c|<1/r and g(p)=c λ_π(p), extended completely multiplicatively with bad values set zero. Higher-power corrections now converge normally to Re z>1/2, no zeros of H there, so F_g=L(z,π)^c H locally along branches. At any zero ρ with Re ρ>1/2 of order m, F_g/ζ has exponent cm−ord_ρζ. If cm is not an integer this conflicts with Theorem 1. With fixed irrational real c∈(0,1/r), all m≥1 give noninteger exponent. Thus RP plus (E) for these signed encodings for π and its dual implies standard automorphic GRH via functional equation, a rigorous conditional positive bridge, not an unconditional counterexample. A complex nonreal c also detects all nonzero m. Rational c could have cm integer even for odd m, e.g. c=1/3 and m=3; the requested universal odd-multiplicity argument is false. Without RP or stronger prime-power control, §2's first-order continuation detects such zeros only to the right of 3/4. The central line must be analyzed at second order, not by using H beyond its proved domain.

## 4. Corrected central branch exponent and an unconditional 37a1 certificate

Let π arise from a non-CM holomorphic GL2 newform with trivial determinant. Normalize its L-function so that its functional-equation center is z=1/2. For |c|≤1/2 and completely multiplicative g(p)=cλ_π(p) at good primes, put g(p)=0 at bad primes. The identities λ(p)^2=tr Sym²(A_p)+1 and tr A_p²=tr Sym²(A_p)−1 give the second-order term of log F_g−c log L:

    1/2(c²λ(p)^2−c tr A_p²) = (c²−c)/2 tr Sym²(A_p) + (c²+c)/2.

Thus exact comparison through order two gives

    F_g(z)= L(z,π)^c ζ(2z)^((c²+c)/2) L(2z,Sym²π)^((c²−c)/2) H₂(z).

At good primes higher terms of logs are O(p^{-3 Re z}) by Deligne; all local logarithms there are well-defined for Re z>0; after removing finitely many harmless bad Euler factors H₂ is the exponential of a normally convergent correction on Re z>1/3, hence holomorphic and nonzero there. Near z=1/2 finite factors are nonzero for the holomorphic elliptic case (or use incomplete L-functions); Sym² L is holomorphic nonzero at 1 by classical symmetric-square cuspidality/nonvanishing, while ζ(2z) has a simple pole. For analytic rank r_an=ord_{1/2} L the true local exponent is

    e(c,r_an)=c r_an−(c²+c)/2.                            (4)

At c=1/2 this equals (4r_an−3)/8, noninteger for *every* integer rank. Thus noninteger central behavior is not just the odd-rank first-order exponent. We give an independent exact rank-one calibration.

For E:y²+y=x³−x (37a1), Δ=37, c₄=48, conductor37 by the reduction criterion (one type I₁ prime). At p37 the singular point is (5,18) and the quadratic tangent is Y²−15 X²; 15 is nonsquare mod37, so the multiplicative reduction is nonsplit, giving global root number −1. Modularity gives the classical weight-two completed Mellin transform Λ(s)=37^{s/2}(2π)^{-s}Γ(s)L(E,s). Splitting its t-integral at t=1 with scale √37 and using f(i/(√37 t))=−t² f(it/√37), the negative functional equation implies Λ(s)=∫₁∞ f(it/√37)(t^{s−1}−t^{1−s})dt. Differentiate at s=1 and integrate each exponential by parts to obtain

    L'(E,1)=2 Σ_{n≥1} (a_n/n) E₁(an),
    a=2π/√37,  E₁(x)=∫₁∞e^{-xt} dt/t.

(The Mellin integral equals the displayed completed normalization; derivative normalization cancels the 1/a from integration by parts.) Uniform exponential decay justifies all interchanges. Counting mod2 gives five points so a₂=−2. Elementary bounds 1<a<11/10, 33/100<q=e^{-a}<3/8 follow from rational bounds on π, square roots, and the exponential Taylor series. Since 1/(1+u)≥e^{-u} for u≥0, E₁(a)≥q/(a+1)>11/70. Also |(a₂/2) E₁(2a)|≤q²/(2a)<9/128. For n≥3 Deligne multiplicative bound |a_n|≤d(n)√n (also valid at the bad multiplicative prime) and d(n)≤2√n give |a_n|/n≤2, hence the absolute tail ≤(2/3)q³/(1−q)<9/160. As 11/70>9/128+9/160, L'(E,1)>0. Negative root number gave L(E,1)=0, so analytic rank is exactly one, also listed in [LMFDB 37.a1](https://www.lmfdb.org/EllipticCurve/Q/37/a/1). This certificate uses classical modularity, Deligne and functional equation, not an unverified rank database claim or BSD. Since L(z,π)=L(E,z+1/2), the normalized zero is at z=1/2, not z=1. Formula (4) gives **exact exponent 1/8** for c=1/2.

The signed central branch is at w=1/2−s in D_s, *outside* Re w>1/2 for every fixed s>0. It obstructs continuation across the central point, not the stated signed-weight GLGA estimate. Dividing by ζ(z) does not change this exponent at real z=1/2, where ζ is nonzero; possible integer-order factors elsewhere cannot remove a fractional exponent. This distinction corrects the proposed unconditional signed refutation, while preserving the stronger unconditional nonnegative result.

## 5. Relation to AMCA and final C3 boundary

AMCA starts with the actual coefficients of −L'/L. A local zero/pole of integer order m yields a simple logarithmic-derivative pole with residue −m (m negative for an L pole); no fractional Euler power is introduced, and the function itself is meromorphic. Thus AMCA is immune to this particular branching obstruction, not automatically true. The full rank-one overlap LGA→AMCA was proved from the source's stated conditional implication in Phase 2; Theorem 1 proves a necessary condition on **any multiplicative-weight enlargement of the stated f=T averaging law**, and (3) excludes the broad nonnegative encodings, but signed extensions have a genuine conditional GRH implication rather than a blanket refutation. A future nonmultiplicative modification can instead use log derivatives, and may replicate or imply AMCA's mixed sector; this has not been ruled out. Actual logical nonimplication from GRH+RP+Hardy–Littlewood+available functoriality is also unproved. The real mixed consequences and countermodels certify a mathematical source/mechanism distinction, not formal independence of open arithmetic propositions.
