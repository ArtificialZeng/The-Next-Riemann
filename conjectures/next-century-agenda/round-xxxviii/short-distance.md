# The short-distance, rare-color, and finite-volume audit

## 1. Exact quadratic ultraviolet calibration (not the interacting continuum theorem)

Use the Round XXXVII convention `exp(N beta sum Re Tr U_p)`, with generators T^a normalized by Tr(T^a T^b)=delta_ab/2. In formal perturbation theory U_e=exp(i A_e^a T^a), the leading gauge-fixed action is N beta/4 times the sum of squares of the linear curls dA. Thus each independent color component has curl covariance

    C(p,q)=g0² P(p,q),  g0²=2/(N beta),

where P=d(d*d)^+d* is the orthogonal projection onto exact 2-cochains; the inverse omits the zero/gauge modes. This defines an exact Gaussian model on any finite periodic lattice, not a proof of convergence of the Wilson integral. In four dimensions the nonzero Fourier mode exterior product by the momentum vector has rank 3, in a six-dimensional space of 2-forms. Translation and lattice-coordinate symmetries imply

    P(p,p)=(V-1)/(2V) -> 1/2

on a box with V sites, with the global zero mode removed.

The leading real plaquette mark is Y_p=1-(4N)^(-1) sum_a F_p,a². Wick gives, exactly in the quadratic model,

    E(1-Y_p)=(1-1/N²) P(p,p)/(2 beta),
    N² cov(Y_p,Y_q)=(1-1/N²) P(p,q)²/(2 beta²).

In particular, at infinite volume the mean deficit is (1-1/N²)/(4 beta), and the planar variance is (1-1/N²)/(8 beta²). It is **variance**, not mean deficit, that is of order beta^(-2).

On the infinite lattice the projection symbol is a ratio of quadratic trigonometric symbols, smooth off the origin, with derivative of order l bounded by C_l |k|^(-l). Partition a punctured momentum ball into dyadic annuli of radius 2^(-j). The Fourier coefficient of the j-th piece at distance R is bounded both by C 2^(-4j) and, by l integrations by parts, C_l 2^(-4j)(R 2^(-j))^(-l). Taking l>4 and summing the two geometric ranges proves |P(p,q)|<=C/(1+R)^4 (the smooth remainder decays faster than any power). With physical r=aR, the leading covariance is O(beta^(-2)(a/r)^8). This is an upper bound; particular tensor components can have zeros. There is no claim of an exact coefficient independent of orientation.

More generally, let J_i be a closed lattice 1-current, A_ij=<J_i,Delta^+ J_j>, and replace each curl by the linear loop circulation. A is positive semidefinite. The real mark's quadratic approximation is

    Y_i=1-(4N)^(-1) sum_a X_i,a²,
    E X_i,a X_j,b=delta_ab g0² A_ij.

For a centered Gaussian vector X with covariance C, its squared-component generating function is det(I-2 C diag(z))^(-1/2). Expansion of log det and extraction of the coefficient of z_1 ... z_m (labels may repeat) gives 2^(m-1)/m times the sum over permutations of cyclic products of C entries. Color independence gives, for m>=2,

    N^(2m-2) kappa(Y_1,...,Y_m)
      = (-1)^m (1-1/N²)/(2 m beta^m)
          sum_{pi in S_m} prod_j A_{pi(j),pi(j+1)}.       (Q)

The formula follows by direct multiplication of N²-1 independent determinant factors. Cauchy-Schwarz for A gives the useful all-order exact bound

    |K_m| <= (m-1)! (1-1/N²)/2 prod_i (A_ii/beta).

This does not use a fixed number of colors. It gives a local source radius for this quadratic model if A_ii/beta stays bounded. It does NOT prove the physical exponential tree bound: perturbative propagators on infinite flat space have algebraic tails. Nor does it control higher interaction corrections, imaginary marks, or the Wilson measure uniformly in a,N,m.

### Intermediate loops and the perimeter order

In Feynman gauge the free lattice propagator is G(x)=(2pi)^(-4) integral exp(ik.x)/sum_mu 4sin²(k_mu/2) dk. The same dyadic argument, now with symbol of order -2, gives |G(x)|<=C/(1+|x|)^2. Its value is nonnegative by the random-walk Green series. For one axis-aligned run of k edges the self-energy sum is

    k G(0)+2 sum_{s=1}^{k-1} (k-s)G(se_1)
       = k D + O(log(k+1)),  D=sum_{s in Z}G(se_1)>0.

The error bound follows by estimating the truncated tail k sum_{s>=k} O(s^-2) and the harmonic sum sum_{s<k} s O(s^-2). For a k by k square the opposite, parallel runs are separated by k steps; their mutual sum is O(1). Adjacent perpendicular runs have zero scalar Feynman-gauge contraction. Therefore A_ii=4k D+O(log(k+1)). This establishes the positive lattice perimeter coefficient without using a continuum regularization.

At fixed k and N the formal leading real trace expectation is 1-(1-1/N²)A_ii/(2 beta). The formal leading log expectation has the same negative term. When k is proportional to beta, the quadratic covariance and all-order bound (Q) remain O(1) at fixed order; when k is physical length/a, the first perturbative coefficient diverges like 1/(a beta). Exponentiating only this term predicts perimeter suppression but is *not* a controlled uniform expansion or an unconditional bound on the interacting loop expectation. The exact Gaussian exponentiation calculation in the companion UV manuscript supplies the corresponding abelian model. For a fixed finite polygon, the perimeter coefficient refers to its noncancelled line current: if a word traverses the same edge in opposite senses, the leading abelian term cancels, even when the noncommutative word does not. Consequently one cannot infer a free-group delta trace on every nonidentity word from perimeter suppression for simple loops. The two-loop band does not control these beyond-leading remainders by itself.

For comparison, two-dimensional Yang-Mills has coupling of positive mass dimension; its continuum scaling holds area times the coupling fixed, not the four-dimensional logarithmic band. The 2D exact calculations in this round are separately labelled.

Primary antecedent for lattice rectangular Wilson perturbation theory: [Athenodorou and Panagopoulos, hep-lat/0509039](https://arxiv.org/abs/hep-lat/0509039). The calculation above concerns the quadratic approximation only.

## 2. Rank-sensitive rare-event theorem (exact, and independent of perturbation theory)

The rare-event model of Round XXXVII demonstrates that a macroscopic trace amplitude separated from the dominant law by probability exp(-cN) can destroy a uniform source disk. One must not assume that *every* instanton-like contribution has a macroscopic amplitude.

Let U_e,V_e be two sets of unitary matrices, and suppose for every edge both agree on a common invariant orthogonal complement of dimension N-r. Their restrictions on the exceptional r-dimensional subspace may be arbitrary. For every closed word, including arbitrarily many repetitions, the two ordered products agree on that complement, and their difference has rank at most r and operator norm at most 2. Hence

    |Tr U_gamma/N - Tr V_gamma/N| <= 2r/N.

Without a common invariant complement, the telescoping expansion proves the weaker bound 2 sum_e rank(U_e-V_e)/N with traversal multiplicities. These are exact trace-norm inequalities for unitary words, not instanton estimates.

For a two-point real mark W=w0+delta_N B with B Bernoulli(p_N), its source is E exp(N²z W). If delta_N != 0 and 0<p_N<1, its zeros are precisely

    z_j=[log((1-p_N)/p_N)+(2j+1)pi i]/(N² delta_N).

If p_N<=exp(-cN r) and |delta_N|<=2r/N, then for all sufficiently large N the nearest zero has real absolute coordinate at least c/4: log((1-p_N)/p_N)>=cNr-log 2>=cNr/2. If delta_N=0 there are no zeros. Conversely an amplitude bounded below independent of N and p_N=exp(-cN) produce zeros at distance Theta(1/N). This proves that low-color-rank effects of the specified form do not furnish the proposed near-origin zero mechanism, whereas macroscopic rare phases can. It does not show real Wilson instantons satisfy either idealization; determinant corrections, dislocations and large-color collective sectors must be estimated with mark amplitudes, not merely their probability.

## 3. Bulk crossover, center charge, and the physical Hilbert space

The commonly quoted large-N bulk location b≈0.36 is in the inverse 't Hooft convention b=1/lambda, so beta=2b≈0.72 in this repository. [Lucini–Teper–Wenger, hep-lat/0502003](https://arxiv.org/abs/hep-lat/0502003) reports numerical bulk/deconfinement evidence, not a uniform rigorous continuum phase boundary. For every bounded B the minimum of the two-loop band diverges to infinity as j→infinity. Thus any fixed finite bulk threshold is eventually outside the band, algebraically; this is not a proof that no additional transition or complex zero occurs there. Nor does a bulk threshold itself bound the radius of all analytic continuations of a cluster expansion. Strong-coupling results are restricted to their proved convergence region.

Center symmetry on the spatial torus is a finite symmetry of the transfer kernel, not an extra quotient imposed by PPCC. The winding trace algebra in Round XXXVII includes center-charged Polyakov loops (under the global center action, not local gauge charge), so the density argument does not omit their nonzero center-character subspaces of the gauge-invariant Hilbert space. If PPCC holds, its finite-lattice gap also bounds every such physical subspace orthogonal to the vacuum. External fundamental test charges and Hilbert spaces with changed Gauss law are different representations: no conclusion is proved there. In particular no area-law string tension follows. Simulation evidence for large-N volume reduction or finite critical physical lengths does not supply a theorem that one L_0(B) works uniformly; see [hep-lat/0309009](https://arxiv.org/abs/hep-lat/0309009) and the numerical finite-volume discussion in the Round XXXVII audit. The proposed lower volume bound is essential and falsifiable.

The infinite-time stationary vacuum used by core PPCC is not the finite-temperature torus trace. The finite-torus holonomy counterexample in the source-zero manuscript therefore imposes a boundary on any stronger version allowing arbitrary compact time and small area, but does not disprove the exact original statement.

## 4. Falsification status

The leading coefficients and exact Gaussian/rank inequalities do not refute core PPCC. They also do not certify its UV uniformity. A proof must bound interaction remainders *simultaneously* in cutoff, color and cumulant order, or derive estimates directly from the Wilson measure. In particular fixed-order weak-coupling asymptotics may not be exchanged either with increasing physical loop edge count or with an all-order source radius. The claim that bare continuum limits are necessarily exactly delta traces is not established by this calculation.
