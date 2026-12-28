# Critical JASR beyond Cartesian boxes: polynomial inverse images and the real-fiber obstruction

28 December 2026. Unconditional extension of the [Round XI–XII JASR boundary](../round-xi/joint-arithmetic-spectral-realization.md). Uses two established pluripotential theorems, expressly credited below. The classical capacity and equidistribution results themselves are not new.

## 1. Critical compact sets: the expected determinant rigidifies the law

Let E⊂C^d be compact, N_m=binom(m+d,d), l_m=dmN_m/(d+1), and Δ_m(x₁,…,x_{N_m})=det(x_j^α) with rows indexed by all monomials |α|≤m. Write D_m(E)=max_{E^{N_m}}|Δ_m| and δ(E)=lim_m D_m(E)^{1/l_m}, the ordinary Fekete–Leja transfinite diameter (not the integer Chebyshev constant). Write A_C(E) for the complex analogue of Round XI all-tensor admissibility: for all k≥1 and every nonzero integral polynomial P in k independent d-variable blocks, ∫log|P|dμ^⊗k≥0. Define R_C(E) via generic single Galois orbit limits of tuples of algebraic integers, all conjugates asymptotically in neighborhoods of E, without total-real restriction. Original A,R on real compact sets use total-real orbits. The determinant-only test means ∫log|Δ_m|dμ^{⊗N_m}≥0 for an unbounded set of m.

**Theorem 1.** If δ(E)<1, even the determinant-only test is impossible. If δ(E)=1, every probability passing the determinant-only test is the normalized pluripotential equilibrium measure μ_E. In particular, if E′⊆E is compact, δ(E)=1 and μ_E(E′)<1, then δ(E′)<1.

Proof. Δ_m is a nonzero integer polynomial. Its maximum is strictly below 1 for all sufficiently large m when δ(E)<1. For δ(E)=1, set M_m=log D_m(E)=o(l_m), l_m comparable to mN_m. On the tested subsequence M_m≥0. Sample N_m independent points with common law μ. The nonnegative deficit M_m−log|Δ_m| has expectation ≤M_m=o(l_m). Markov gives deficit/l_m→0 in probability. For any finitely many continuous tests, empirical averages converge in probability to their μ-integrals by variance O(1/N_m). By diagonal choice along a further subsequence, select deterministic configurations with both deficit/l_m→0 and empirical measures tending to μ. They are asymptotically Fekete. Apply the established [Berman–Boucksom–Witt Nyström asymptotically-Fekete equidistribution theorem, 0907.2820 Theorem C/(0.10)](https://arxiv.org/pdf/0907.2820) to E in the affine chart of P^d with O(1), unweighted determinant. Positive diameter guarantees nonpluripolarity. The empirical limit is μ_E. If δ(E′)=1, maximizers on E′ would themselves be asymptotically Fekete for E, with limit μ_E supported on closed E′, contradiction. Monotonicity gives δ(E′)≤1. QED.

For completeness R_C⊆A_C by the Round XI norm induction. One-block norm ∏_σ P(σa) is a nonzero rational integer (genericity and integrality). In k blocks choose a nonzero coefficient when P is treated as polynomial in the last k−1 blocks, so it does not vanish on late first-block orbits. Multiplying P over the entire first-block orbit gives a nonzero integer polynomial in k−1 blocks; induction yields its nonnegative log integral against the remaining limiting laws. Divide by first-orbit size; pass to the limit in the first block by upper semicontinuity of log|P| bounded above on a common compact neighborhood. This handles repeated-sample diagonal zeros by taking limits block-by-block rather than evaluating a determinant on a single finite orbit with replacement.

## 2. Exact resultant and reality criterion

Fix d≥1 and B=[−2,2]^d. Let F=(F₁,…,F_d):C^d→C^d have integral coefficients, common degree e≥1 and leading forms F_i^h with no common projective root. The regular map has nonzero integral multivariate resultant R=Res(F^h), normalized to 1 on coordinate pure powers. Let E=F^{-1}(B) be the **whole complex inverse image**, K=E∩R^d its real locus. For empty K the measure sets are empty.

**Theorem 2 (exact dichotomy).** If |R|=1 and E⊂R^d, then A(K)=R(K)={μ_E}, with, for every continuous h,

$$
\int h\,d\mu_E=\int_B \frac{1}{e^d}\sum_{F(x)=y} m_x h(x)\,d\rho^{\otimes d}(y),
$$

where ρ is arcsine probability and m_x is local holomorphic multiplicity. Arbitrary branch lifts of the generic cyclotomic sequence below give this same limit, all conjugates in K. If |R|>1 or E contains any nonreal point, δ(K)<1 and A(K)=R(K)=∅ (diameter zero for empty K). Even real surjectivity onto B does not rescue discarded complex sheets.

Proof. δ(B)=1: use products of monic Chebyshev C_j(2cosθ)=2cos(jθ), j≥1, C₀=1, in the determinant. The basis change is unit triangular and entries ≤2^d. Hadamard gives D_m(B)≤(2^d√N_m)^{N_m}, normalized log tending to zero. Conversely product arcsine has diagonal Gram matrix with diagonal products of 1 and 2; the squared determinant expectation on independent points is N_m! times the Gram determinant, by expanding the two permutation sums. Thus D_m(B)≥1.

By [DeMarco–Rumely, Transfinite diameter and the resultant, Theorem 1.1](https://arxiv.org/pdf/math/0601109),

$$
\delta(E)=|R|^{-1/(de^d)}\delta(B)^{1/e}=|R|^{-1/(de^d)}.
$$

The leading forms have no common projective zero, so F extends to a projective morphism. Their joint norm has positive lower bound on the complex unit sphere, hence ∥F(x)∥ grows at least c∥x∥^e asymptotically. Thus F is proper and has finite fibers (bounded complex affine algebraic subsets are finite, by the maximum principle for coordinate functions on positive-dimensional compact analytic components). No homogenized solution to F_i(x)=y_i lies at infinity, hence Bézout gives e^d solutions counted with multiplicity, including every target. Local holomorphic degree conservation for a proper finite map gives continuity of full fiber sums even at critical values. If |R|>1 use Theorem 1 and monotonicity.

Suppose |R|=1. Every solution x above an algebraic-integral y is algebraic (finite fiber over Qbar) and integral at every finite place. If M=max_i|x_i|_v>1, choose |x_j|_v=M, divide each equation by x_j^e. Lower terms and right-hand side reduce to zero; normalized coordinates x_i/x_j have one entry 1. The leading forms would vanish simultaneously at a projective residue-field point, impossible since the resultant is a unit. Thus each coordinate is an algebraic integer. If every conjugate of y lies in B, every conjugate of x lies in E.

Take d distinct odd primes p_{i,n}→∞ and y_{n,i}=ζ_{p_{i,n}}+ζ_{p_{i,n}}^{-1}. Joint conjugate measures converge to product arcsine by the Chinese remainder factorization of cyclotomic Galois groups and Riemann sums (including the real subfields). Genericity follows since a nonzero polynomial zero set cannot carry the full-dimensional absolutely continuous limit. For **any** x_n above y_n, x_n is generic: a proper Q-defined hypersurface has proper closed image under finite F (dimension), cut out in particular by a nonzero integral polynomial. Every such sequence is bounded with all conjugates in E, and every subsequential weak limit is in A_C(E) by norm induction. Theorem 1 forces μ_E, so all choices converge to μ_E. If E is real, this proves both A(K) and R(K) equal its singleton.

To identify μ_E, choose all e^d roots over y_n. Eventually y_n avoids the proper algebraic critical-value locus by genericity; roots are then distinct. The average of these e^d single-orbit laws equals the uniform law over all fibers of the target orbit: an orbit with b points in the selected fiber contributes b identical laws and has b times the size of the target orbit points. All slots converge to μ_E by arbitrary-choice convergence. Continuity of full fiber sums proves the claimed integral formula. If some x₀∈E is nonreal, a nonnegative continuous test supported in a small nonreal neighborhood and positive at x₀ has a positive fiber sum at F(x₀), continuous there. Full support of product arcsine on B implies positive integral even at a boundary target; hence μ_E(K)<1. Theorem 1 then forces δ(K)<1, eventually sup|Δ_m|<1. QED.

## 3. Coupled four-sheet calibration and real-sheet failure

For integers a,b put F=(x²−a,y²−b−x). The leading forms have resultant 1. Over u,v∈[−2,2], x=±√(a+u), y=±√(b+v+x). Whole inverse image real iff a≥2, b≥2 and (b−2)²≥a+2. Necessity at u=−2 and at u=2,v=−2 on negative x, sufficiency by same global extremes. Real surjectivity only needs a≥2 and b−2+√(a−2)≥0 by choosing positive x. Thus F_{3,5} has full real criticality, F_{3,3} is real-surjective but has strict capacity gap: u∈(0,2), v∈(−2,−3/2) on negative x gives b+v+x<0.

For F_{3,5}, choose independent arcsine U,V and independent fair signs: X=ε√(3+U), Y=ε′√(5+V+X). Four separated full-dimensional sheets, not product. E X=E Y=0, E X²=3, E X⁴=11, E Y²=5, E Y⁴=30, Cov(X,Y²)=3. For all r,s≥0 the conditional moment given u,v vanishes if s odd; for s=2j it equals

$$
\sum_{0\le k\le j,\ r+k\text{ even}}{j\choose k}(b+v)^{j-k}(a+u)^{(r+k)/2}.
$$

Expand (b+v+X)^j and average signs. Arcsine moments U^{2h} average binom(2h,h), odd zero, by constant Laurent coefficient. The exact quotient-ring multiplication matrices on basis 1,x,y,xy, x²=a+u, y²=b+v+x have same normalized trace formula for rational parameters even for complex/repeated roots. Hence a genuinely coupled arithmetic law. Replacing x² by c x², integer |c|>1, gives resultant c², whole inverse-image diameter |c|^{-1/4} in d=e=2.

## 4. Comparator and scope

The new step is the expected-determinant rigidity/reality criterion with arbitrary branch single-orbit realization. Established capacity and equidistribution are indispensable inputs. [Maʻu 2111.08368](https://arxiv.org/abs/2111.08368) gives another pullback formula proof in C²; [Bayraktar–Efe 2603.01684](https://arxiv.org/abs/2603.01684) scalar dynamical Fekete–Szegő analogue; [Smith, Annals 2024](https://annals.math.princeton.edu/2024/200-1/p02) scalar realization. See [firewall](firewall-analytic.md) for September Qu–Yang arithmetic surfaces. This theorem does not settle JASR on arbitrary critical or supercritical compact sets, or separate tensor orders generally. Exact checks support explicit algebraic identities, not the analytic equidistribution theorem or priority.
