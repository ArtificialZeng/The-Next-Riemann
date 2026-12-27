# Exact connected-current models and two-world anti-collapse theorems

The following calibrations are deliberately distinguished from the four-dimensional weak-coupling conjecture. They are actual nonzero higher cumulant models, not proofs of PPCC on its central Wilson trajectory. They allow us to optimize and falsify the joint normalization before making a claim about continuum gauge theory.

## 1. Exact non-Gaussian noncommuting-mark refresh model

Let M=N². Independently for each color-count slot j=1,…,M, take a stationary continuous-time Markov chain on {−1,+1} which refreshes from a biased distribution π at rate λ>0. Its transition operator at time t is e^(−λt)I+(1−e^(−λt))Π, Π projection to constants. It is reversible, positive in Hilbert space, and the nonconstant sector has spectral gap λ. To give an exact noncommuting holonomy readout represent the spin by two SU(2) matrices A=iσ_x and B=I (spin +1) or iσ_z (spin −1), using the Pauli matrices. In the first state their commutator is I and in the second −I. Normalized trace of A B A^−1 B^−1 is the spin; simultaneous independent random gauge conjugations do not change it. Thus the mark resolves a genuinely noncommuting word versus a commuting word. This is a replica/color-count model of non-Abelian marks, not the SU(N) Wilson distribution.

Set W_N(t)=M⁻¹ Σ_j X_j(t). It is bounded, non-Gaussian at finite N, and has nonzero connected moments (choose π(+)=1/3 to make the third cumulant nonzero). We prove a full PPCC-type law in the physical time direction for all source orders.

For ordered times t_1≤...≤t_m put q_i=e^(−λ(t_(i+1)−t_i)). At first regard the q_i as independent parameters in [0,1] of the successive refresh transitions. For any subset A of time labels the joint moment of the corresponding spin factors is a polynomial in these parameters: each consecutive selected transition is QI+(1−Q)Π with Q the product of q_i over the intervening gaps. Each transition can be written Π+Q(I−Π), and the operator sup norms are ≤1 and ≤2 respectively. Multiplication by a bounded mark has norm at most one. Hence the sum of absolute coefficients of the moment polynomial is at most 3^(|A|−1), also for repeated times (formally allow q=1). This works equally for different bounded functions of the two states.

The cumulant is the signed sum over partitions with coefficients (k−1)! for k blocks, so its coefficient ℓ¹ norm is at most 3^m Σ_π (|π|−1)! ≤ 6^m m!: an ordered partition of [m] can be encoded by a permutation listing each block internally in increasing order and by cuts between blocks, at most m!2^(m−1) possibilities. If any q_i=0, the chain is refreshed independently at that gap, making the two groups of marks independent; their joint cumulant vanishes. The polynomial is consequently divisible by every q_i and their product (the q_i are independent indeterminates, so vanishing on the unit hypercube face implies the polynomial identity). On [0,1] its absolute value is bounded by the coefficient ℓ¹ norm times Π q_i. This product is e^(−λ(t_m−t_1)), exactly the minimum spanning tree cost factor for time points.

Independence of the M chains and log moment generating functions give

    κ_m(W_N(t₁),…,W_N(t_m)) = M^(1−m) κ_m(X(t₁),…,X(t_m)).

Hence

    |N^(2m−2)κ_m(W_N(t₁),…,W_N(t_m))|
       ≤ 6^m m! e^(−λ span(t)).

All orders, mixed times and nontrivial rank scaling occur in one rigorous model. For the biased spin E X=−1/3, Var X=8/9, κ₃(X)=−2 E X Var X=16/27, so the normalized third cumulant at coincident times is exactly 16/27. The corresponding rescaled sum has the predicted Gaussian fluctuations as N grows, without making the finite model Gaussian.

## 2. Determinantal non-Gaussian quadratic matrix readouts

Let z(t) be a stationary standard proper complex Gaussian vector in C^d with E[z(t)z(s)^*]=e^(−λ|t−s|)I_d. Take M=N² independent copies, interpreted as the color-index pairs of d independent normalized complex Gaussian N×N matrix species G_l(t) (entries z_l/√N). For each Hermitian d×d mark Q with bounded norm put

    W_Q(t)=(1/M)Σ_(color pairs p) z_p(t)^* Q z_p(t)
          =(1/N)Σ_(l,k) Q_lk Tr(G_l(t)^* G_k(t)).

This includes noncommuting matrix species and quadratic composite observables, with Q coupling species; the variables W_Q are not Gaussian even though the underlying field is. This is a solvable matrix fluctuation model, not an interacting Yang–Mills construction.

For distinct labelled times/marks form the stacked covariance K_(ij)=e^(−λ|t_i−t_j|)I_d and diagonal source block D(z)=diag(z_i Q_i). The Gaussian integral for one color pair is

    E exp(Σ_i z_i z(t_i)^* Q_i z(t_i))=det(I−K D(z))^(−1).

It holds near the source origin by representing the stack as K^(1/2) times standard Gaussian and diagonalizing for real small sources, then analytic continuation. Singular K from repeated times is harmless. Taking the logarithm and expanding in traces gives Σ_(l≥1) tr((K D)^l)/l. The exact labelled mixed order-m derivative is

    κ_m = (1/m) Σ_(π∈S_m)
             Tr(Q_(π₁)…Q_(π_m)) Π_(j=1)^m e^(−λ|t_(π_j)−t_(π_(j+1))|),

where π_(m+1)=π₁ (reversing the cycle convention yields the same sum). This follows by extracting the z₁…z_m coefficient, only length m contributes. The trace is sensitive to noncommuting Q products. Each absolute trace is at most d Π||Q_i||; the total cycle length dominates the minimum connected tree cost. Thus after averaging colors,

    |N^(2m−2)κ_m(W_{Q_i}(t_i))|
       ≤ d (m−1)! Π||Q_i|| e^(−λ L({t_i})).

In particular for d=1, Q=1 at one time, single-copy |z|² is exponential with κ_m=(m−1)! for all m. The pressure has a singularity at source z=1 exactly, independent of N after the planar scaling. For Q marks on multiple species the trace products need not reduce to scalar products of individual expectations, and the determinant is the exact common source functional. This provides a second exact full-order calibration on a matrix-valued correlated system. Its unbounded observables still have the indicated local source germ; PPCC itself only claims the bounded Wilson recipe class.

## 3. Strong anti-collapse I: positive physical transfer and exact equal-time planar pressure are insufficient

Consider M=N² independent fair spins at a given time, with the **joint configuration** refreshed from its full stationary product law at rate λ (the whole vector is refreshed together, not independently per spin). This is an exact positive reversible transfer process:

    T_t=e^(−λt) I+(1−e^(−λt))Π.

The nonconstant spectrum has gap λ, independent of N. In every single time slice W=(1/M)Σ X_j has the exact pressure

    N^(−2) log E exp(N² z W)=log cosh z,

analytic on |z|<π/2 and with all coincident-time cumulants having planar normalization. Under all finite time translations the ordinary leading factorization estimate also holds for this mark: since |W|≤1 and E W²=N⁻², Holder/Cauchy on any two factors bounds |E∏_(i=1)^m W(t_i)|≤N⁻² for m≥2, and each individual mean is zero.

However, at distinct times 0,t>0 put p=e^(−λt)∈(0,1), A=W(0), B=W(t). With probability p they are equal; otherwise independent. Both have mean zero, variance V=1/M, and fourth cumulant −2/M³. Thus

    E A² B² = p E A⁴ + (1−p)V²,
    E AB=pV,
    κ(A,A,B,B)=E A²B²−V²−2(E AB)²
              =2p(1−p)M⁻²−2p M⁻³.

Therefore

    N^6 κ(A,A,B,B)=2p(1−p)N²−2p →+∞.

The desired PPCC order-four bound at any fixed t and mark weights would be finite. This exact countermodel has positive gap, exact **all-order equal-time planar pressure**, and leading joint-time factorization, yet fails a single mixed connected current. It distinguishes independent color dynamics from globally correlated temporal refreshs, although both have the same single-time distributions and the same nonzero spectral gap. This is not a logical independence theorem about actual Yang–Mills, but an unconditional model-category obstruction to reconstructing the mixed law from the two projected laws.

The two model chains are also indistinguishable by single-time cumulants for *every* order. They are distinguished by a mixed fourth derivative of the same joint log-source functional. The rank-four information cannot be supplied by a scalar physical spectrum or a time-zero trace distribution.

## 4. Strong anti-collapse II: fixed-order all-time planar scaling and gap need not give analytic sources

Let a process have independent Bernoulli values at every integer time, with rare event probability p_N=e^(−N). Its transfer operator is projection to constants; equivalently use the stationary continuous-time refresh process of rate λ, for which the spectral gap is λ. For every fixed m, all connected cumulants of a finite list of times are O_m(p_N): in the Bernoulli refresh chain each nonempty joint moment is at most p_N (the probability of one at every marked time is no greater than its first marginal). The cumulant partition formula then gives the bound with a constant depending on m. The argument in §1 also supplies exponential tree decay with coefficient O_m(p_N): in the polynomial moment expansion every constant or variable coefficient has O_m(p_N), since it is a linear combination of moments at q_i∈{0,1}, each bounded by p_N; factor the gaps as before. Hence for each fixed m the normalized (N^{2m-2}) connected cumulants can remain bounded uniformly in N with exponential time decay. This gives fixed-order planar scaling, not uniform analytic control in m.

For a single time, the source partition function at the planar source scale is

    Z_N(z)=1−p_N+p_N exp(N²z).

Its nearest zeros include

    z_N=[log((1−p_N)/p_N)+iπ]/N²=1/N+o(1/N)+iπ/N².

They tend to zero. Consequently no C^m m! uniform connected-current bound can hold at all m, because §4 of architecture.md proves such a bound forces a uniform zero-free weighted source neighborhood. Uniform variance scaling, any finite list of fixed-order cumulant tests and a positive transfer gap are not sufficient. This addresses an even stronger comparator than §3. It also suggests the rare-event attack on nonperturbative topological or phase sectors: probability scales e^(−cN), as opposed to e^(−cN²), could matter at sources of order N². No claim is made that such exceptional events actually carry incompatible loop deviations in the Wilson model.

## 5. Genuine compact-group calibrations and winding obstruction

At Wilson β=0 all edges on a finite lattice are Haar independent. A simple plaquette product is Haar (condition on all but one edge), and collections with disjoint edge sets are independent. In SU(N) Haar measure, Schur orthogonality for the fundamental representation gives E Tr U=0, E|Tr U|²=1. For N≥3, central scalar invariance gives E(Tr U)²=0 (choose a center scalar with square not one); hence Var(Re Tr U/N)=1/(2N²). For N=2 its trace is real and the variance is 1/N². Thus the normalized second current is nonzero and of the exact predicted planar order, with disjoint-support mixed cumulants zero. Independent Haar matrices U,V give another non-Abelian word test:

    E[(1/N)Tr(UVU^*V^*)] = 1/N²,

by averaging U V U^* to (Tr V/N)I and then applying orthogonality. In U(1) the same commutator word is identically 1. These are exact Haar/strong-coupling endpoint calibrations, not a proof of the all-order law at Haar for arbitrary overlapping loops, much less the weak-coupling continuum band.

One must not omit winding from source complexity. In U(N) Haar measure,

    E|Tr U^k|² = min(k,N),   k≥1.

A short derivation uses the CUE eigenangle density |det(e^{ijθ_l})_(0≤j<N)|²/N! relative normalized circle product measure. Expansion and integration yield the two-point kernel K(θ,φ)=Σ_(j=0)^(N−1)e^{ij(θ−φ)}, with two-point density N²−|K|². The diagonal part of the trace-square expectation is N. The constant N² term in the off-diagonal integral drops for k≠0; the |K|² term counts pairs j,l with j−l=−k, namely max(N−k,0). This proves the formula. Its modulus-square is invariant under multiplying U by a central U(1) scalar; Haar on U(N) is the pushforward of independent Haar SU(N) and uniform central scalar, so the identity holds in SU(N) as well. If k and 2k are not divisible by N, the normalized real mark has mean zero and variance k/(2N²) for k<N by center invariance. Choose k=floor(N/3) for N≥4. The planar-normalized variance grows like N/6. A uniform weight using only physical length and support diameter would fail already at β=0 for one plaquette wound k times with a=N^(-2), whose total physical length tends to zero. Counting runs/winding in q avoids this simple trap. This is an obstruction to an unweighted all-trajectory extension, not a direct counterexample within the stated UV band.

## 6. Massless-sector and infrared-topology clearance

The core applies to non-Abelian SU(N) Wilson transfer in the physical Hilbert space generated by loop polynomials. A claim of spectator-proof gap for the tensor product of that space with an unrelated massless field would be false. In a massless noncompact free U(1) Maxwell field, the Euclidean Green function is G(x)=1/(4π²|x|²). A gauge-invariant curvature component at separation x=(0,0,0,t) has covariance −(∂₁²+∂₂²)G(x)=1/(π² t⁴). Smearing both insertions with compactly supported smooth unit-integral test functions leaves the same leading coefficient by Taylor expansion. No positive physical exponential bound of the required m=2 kind holds for this field. A tensor product with any gapped gauge sector retains this massless observable; a loop-only bound cannot prove its gap. The specified density of the pure gauge lattice Hilbert space is what avoids this mistake. No assertion about compact four-dimensional U(1) at a particular coupling is inferred from this continuum free-field computation.

There is an independent obstruction to trying to replace the physical transfer problem by a topological IR theorem. Freedman–Kitaev–Nayak–Slingerland–Walker–Wang, [Universal manifold pairings and positivity](https://arxiv.org/abs/math/0503054), §4, exhibit contractible marked corks with all four glued doubles diffeomorphic to S⁴ yet with exterior gluing distinguished by Donaldson invariants. If a positive Hilbert gluing assignment sends the two marked states to v_0,v_1 and all four gluing entries differ from one common scalar by at most ε, then ||v_0−v_1||²≤4ε, so any uniformly bounded exterior vector detects at most 2||w||√ε. The constant is sharp (take v_±=(√(1−ε),±√ε)). If a boundary physical generator H has gap μ and the ground-projected marked vectors satisfy exact topological double gluing, their difference has zero ground projection and the spectral theorem gives ||e^(−TH)(v_0−v_1)||≤e^(−μ T)||v_0−v_1||. Persistent exotic detection would require losing one assumption (positive topological gluing, gap, or bounded readout). Mass gap alone cannot force topological gluing: tensor with the invertible local scalar factor exp(−c∫R_g² dV), additive across product collars; it shifts cylinder energies by a scalar, not the relative gap, while ∫R² in dimension four is scale-invariant and metric-dependent. PPCC is a metric Wilson-word current, not a claim that the gapped IR is a positive topological theory detecting exotic smooth structure. This is why the tempting direct Yang–Mills/topology coupling was rejected.

## 7. Summary

The first two models establish the full joint bound in explicit non-Gaussian readout settings by exact mechanisms (refresh divisibility and matrix determinant cycles). The Haar mark provides a genuine SU(N) calibration and quantifies the winding barrier. The shared-refresh and rare-event countermodels prove that the mixed physical/color hierarchy is not automatically encoded by positive gap, equal-time planar pressure or fixed-order planar factorization. The unresolved task is attaining the law for an actual correlated Wilson UV trajectory. None of the toy positive models substitutes for that step.
