# Exact winding selection, curvature cancellation and directional flux information

## 1. Model and invariant marks

Let d≥1 and L≥5, N=L^d, Λ=(Z/LZ)^d. Use hopping +1 on nearest-neighbor edges and diagonal V(x)∈R; the conventional positive or negative Laplacian differs by a sign and/or scalar shift, neither affecting the substance of our claims. A disorder strength λ can be absorbed into V. Let H_θ on ℓ²(Λ) have unit-modulus oriented hopping phases with zero plaquette flux and prescribed holonomies exp(iθ_i) along the coordinate circles. Use either a uniform phase θ_i/L on each positive i-hop or a cut with all holonomy on one seam. Gauge conjugacy identifies their eigenvalues and diagonal resolvents. We work with real θ∈(R/2πZ)^d.

An actual finite marked spectral object is the positive two-energy measure
$$
\Pi_{\theta,\phi,Q}=\frac1N\sum_{j,k}|\langle u_j(\theta),Q u_k(\phi)\rangle|^2
\delta_{(E_j(\theta),E_k(\phi))},
$$
where Q is a specified unitary identification of the two fibers (a spatial modulation, or an identification in the fixed uniform gauge). In degenerate subspaces use the trace of the product of spectral projections, so the result is basis-independent. Under independent changes of the two gauges U_θ,U_φ the mark changes as Q↦U_θ Q U_φ*, making the measure invariant. Averaging over V is permitted. Its marginals are the two normalized counting measures, by Parseval. At θ=φ,Q=I it is supported on the energy diagonal; it does **not** encode the microscopic point-process pair correlations by itself. Those require separate trace products, not a single operator trace.

For bounded spectral tests f,h, the pairing with f(E)h(E') is exactly N⁻¹ Tr[f(H_θ)Q h(H_φ)Q*]. In particular, resolvents and time propagators are tests of this same coupled measure. Cross-twist identification must be specified: independently choosing gauges and then silently setting Q=I is not invariant. Flux response, not just the scalar spectrum at θ=0, is observable here.

## 2. Exact winding selection theorem

For every integer n≥0,
$$
\operatorname{Tr}H_\theta^n=\sum_{w\in\mathbb Z^d} a_{n,w}(V)e^{i\theta\cdot w},
\qquad |w|_1\le\lfloor n/L\rfloor .
$$
Proof: expand the matrix product into closed walks of n steps, permitting diagonal stays. Lift a starting vertex to Z^d. Each hop lifts to its coordinate step, and the net hop displacement is Lw. The phases multiply to exp(iθ·w), including in cut gauge. Since at least L|w|₁ hops are needed, the support assertion follows. Weights are the product of V at stays and +1 at hops. These coefficients are real, with a_{n,w}=a_{n,-w} by reversal.

Thus for **every** potential, all polynomial trace observables of degree < L are exactly flux-independent. At n=L the only nonzero-winding walks are straight full coordinate cycles, one for each oriented direction and starting site. Consequently
$$
\operatorname{Tr}H_\theta^L-\operatorname{Tr}H_0^L
=2N\sum_{i=1}^d(\cos\theta_i-1).
$$
The threshold L is sharp, including with disorder. The identity also shows why a bounded number of low-order moments cannot recover a winding current. For |z|>2d+||V||∞ the convergent Neumann expansion of Tr(H_θ-z)⁻¹ has its first flux-dependent coefficient at z^{-(L+1)}.

## 3. Exact directional non-reconstruction on actual diagonal-disorder tori

For an i-parallel coordinate line ℓ (a circle of L sites), let
$$ h_2(V|_\ell)=\sum_{x\in\ell}V(x)^2+\sum_{x<y\in\ell}V(x)V(y)
=\tfrac12[(\sum_\ell V)^2+\sum_\ell V^2]. $$
Then the oriented unit-winding coefficient obeys
$$
a_{L+2,e_i}(V)=a_{L+2,e_i}(0)+(L+2)\sum_{\ell\parallel i}h_2(V|_\ell).
\tag{1}
$$
Indeed the hop count is L or L+2, by parity of the lifted displacement. L+2 hops contain no stays and are independent of V. With L hops all run in the positive i-direction, and there are exactly two stays. Count paths with one distinguished hop, and rotate so that hop is first. Each path has L choices of distinguished hop; each path with first hop has L+2 rotations counted with multiplicity. After the first hop the L gaps after successive hops are indexed by the L vertices of the line. The two stays are distributed among these gaps, giving h₂. There are L choices of the starting vertex, hence multiplier L+2 per line after dividing by L. This argument weights consecutive stays at the same vertex by V², as required.

For d≥2, put V=A at 0 and V=B at e₁, zero elsewhere. Let V' be the coordinate-swap image interchanging directions 1 and 2. Their zero-flux Hamiltonians are permutation conjugate, so their exact spectra, multiplicities and basis-invariant unordered participation data agree. Yet the difference in (1), for a fixed direction 1, is (L+2)AB. With AB≠0 it is nonzero.

The phenomenon is not confined to two exceptional configurations. The difference for general V and its coordinate swap is a nonzero real polynomial, so for independent absolutely continuous diagonal potentials it is nonzero almost surely. The law of V and its rotation is identical for iid variables. If this oriented mixed response were a deterministic measurable function of the full zero-flux scalar spectrum almost surely, rotation would preserve that function and yield a contradiction on a full-measure intersection. Thus the exact directional winding response is not measurable with respect to the unmarked scalar eigenvalues. This is a genuine single-model information obstruction, not a proof that a conjecture about iid Anderson spectra cannot have other implications. It does not distinguish the *annealed rotated laws*, which are alike by symmetry.

## 4. Signed curvature annihilation

Suppose V has an absolutely continuous joint law. The eigenvalues at θ=0 are almost surely simple: the discriminant is a polynomial in V not identically zero, as is seen by taking diagonals far apart relative to the hopping norm. Complex conjugation identifies H_θ with H_{-θ}; at the simple point individual local eigenvalue branches are even on each flux line, and E_j'(0)=0.

If κ_{ji}=∂²_{θ_i}E_j(0), differentiating the winding identity now gives
$$ \sum_j F'(E_j)\kappa_{ji}=0 \quad(\deg F<L). $$
At F(E)=E^L the sum is −2N. A trace-level second derivative avoids small-denominator branch singularities; explicitly, for differentiable simple branches and smooth F,
$$
\partial^2_{\theta_i}\operatorname{Tr}F(H)=
\sum_j F''(E_j)(E'_j)^2+\sum_jF'(E_j)
\left(\langle u_j,H''u_j\rangle+2\sum_{k\ne j}
\frac{ |\langle u_k,H'u_j\rangle|^2}{E_j-E_k}\right).
$$
This follows from differentiating H u_j=E_j u_j in an orthonormal eigenbasis. Pairing the two ordered terms (j,k),(k,j) cancels the singular denominator in the trace (divided differences of F' extend continuously). Therefore individual curvature tails and signed smoothed curvature are different observables.

Assume now ||V||∞ bounded independently of L, and B>2d+||V||∞. Expand F(Bx) in Chebyshev polynomials T_n(x), coefficients c_n. At real θ, |Tr T_n(H_θ/B)|≤N. By §2 this trace is a trig polynomial of degree ≤floor(n/L) in θ_i; each Fourier coefficient has modulus ≤N. Its second derivative has absolute value ≤2N∑_{1≤m≤n/L}m²≤2N(n/L+1)^3, and is exactly zero for n<L. For F smooth on a neighborhood of [-B,B], the coefficients decay faster than any power by integrating the cosine Fourier expansion of F(B cos t) by parts. For F analytic on a neighborhood they decay exponentially by shifting t into a strip. In either case the derivatives of the series converge uniformly. Since E'_j(0)=0, we have
$$
N^{-1}|\sum_j F'(E_j)\kappa_{ji}|\le
2\sum_{n\ge L}|c_n|(n/L+1)^3,
$$
superpolynomially small in L for smooth F, exponentially small for analytic F. This **samplewise cancellation holds also in a metallic regime**; no localization premise occurs in the proof. It refutes any universal positive signed energy-smoothed curvature identification with a nonzero diffusion coefficient, even after polynomial scaling in L. Absolute curvature, flux differences, and positive current-current spectral weights evade this particular cancellation. A proof of their metallic laws remains open.

## 5. Time-reversal and genuine flux

At θ with every θ_i equal to 0 or π modulo 2π the cut-gauge matrix is real; one must not assert the GUE class for every nonzero twist. More precisely a site-diagonal antiunitary D K (K conjugation) commutes with H_θ iff the conjugated edge phases can be made identical by a gauge, which requires exp(2iθ_i)=1 around each fundamental cycle. Necessity by multiplication along cycles, sufficiency by choosing edge phase ratios consistently along a spanning tree; their holonomy is then trivial. This statement concerns the physical local time-reversal symmetry, not an arbitrary eigenbasis-dependent conjugation of a Hermitian matrix.

For an open box a constant vector-potential phase is exactly a site gauge, and all curvatures vanish identically even when the corresponding infinite-volume local physics is conducting. For a fixed holonomy on a torus, the infinite-volume local limit also loses the holonomy. Section [localized-flux](localized-flux.md) quantifies this at nonzero resolvent height. Consequently neither infinite-volume spectral type nor fixed-twist scalar GOE/GUE by itself determines a mixed winding-current law.

## 6. Unbounded-potential upgrade: compact energy tests without any diagonal bound

The signed-curvature conclusion also holds uniformly over **all** real diagonal potentials, including Gaussian disorder, for any f∈C_c^∞(R) in place of F'. In particular,
$$
\sup_V N^{-1}|\partial_{\theta_i}^2\operatorname{Tr} F(H_\theta)|\le C_{f,A,d}L^{-A}
\qquad(A>0),\quad F'=f.\tag{2}
$$
The supremum here is a trace-level derivative, well-defined also at degenerate matrices. At θ=0 for a simple spectrum it is the signed curvature sum.

Proof: write H=D+A_θ with D diagonal; the interaction-picture expansion of e^{it(D+A_θ)} is the time-ordered hopping series. Its n-hop term is an integral over a simplex of volume |t|^n/n!, with diagonal exponentials of modulus one and n nearest-neighbor hops. By the same winding argument, its trace has no θ-dependence for n<L. For n≥L the second derivative in any one θ_i introduces (−w_i²), bounded by (n/L)². Hence its normalized absolute second derivative is bounded by
$$
\sum_{n\ge L}(n/L)^2 (2d|t|)^n/n!.
$$
Take c=(16ed)⁻¹ and |t|≤cL. Using n!≥(n/e)^n, each term is at most (n/L)²·8⁻ⁿ (|t|/(cL))^n. Summing gives O(8⁻ᴸ |t|/(cL)), including integrability at t=0 after division by |t|. At arbitrary t the ordinary twice differentiated unitary Duhamel formula instead bounds N⁻¹|∂² Tr e^{itH}| by |t| ||H''||+t²||H'||²≤C_d(|t|+t²), uniformly in the diagonal potential and L; this follows by integrating the two first derivatives over the ordered time simplex and the one second derivative over the interval, using unitarity.

With Fourier convention f(E)=(2π)⁻¹∫ f̂(t)e^{itE}dt, the scalar identity
$$ F(E)-F(0)=(2\pi)^{-1}\int \widehat f(t)\frac{e^{itE}-1}{it}dt $$
follows by differentiating in E and equality at zero. Apply matrix functional calculus and differentiate the trace twice using the bounds above. For |t|≤cL use the exponentially small estimate; for |t|>cL use the Duhamel bound after dividing by |t|, and rapid decay of f̂. This proves (2) for every A; if f̂ decays exponentially the result is exponentially small. No bound on ||D|| occurs. Thus even large Gaussian site values cannot defeat the signed-curvature cancellation. The argument avoids invoking a disorder-dependent spectral cutoff or uniform polynomial approximation on a growing energy interval.
