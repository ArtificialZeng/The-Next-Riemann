# Critical Euler angular tensors: exact nonconvergence and logarithmic-averaging obstruction

**Original research derivation, 27 December 2026.** Three unconditional results; no new SSS nominee. The central obstruction is that the complete angular third-order defect is not an invariant even when the canonical energy defect is identically zero.

## 1. Exact critical shears

On T^3=(R/2πZ)^3 let spatial averages be normalized. Write δ_r u(x)=u(x+r)-u(x), and consider the symmetric tensor

$$Q_\ell(\omega)=\ell^{-1}\langle (\delta_{\ell\omega}u)^{\otimes3}\rangle,\quad \omega\in S^2.$$

Take an integer b>=16 divisible by 4 and arbitrary signs σ_j=±1. Define

$$f(y)=\sum_{j\ge1}b^{-j/3}(\cos(b^j y)+\sigma_j\sin(2b^j y)),\qquad u(x)=(f(x_2),0,0).$$

**Proposition.** Every such u is a stationary weak incompressible Euler solution in C^(1/3), with exact local energy conservation and zero Duchon–Robert flux at every scale for every smooth compactly supported mollification kernel, not only rotationally invariant kernels.

Uniform convergence follows from the geometric coefficient series. For a small |h| choose N with b^N|h|<=1<b^(N+1)|h|. Low frequency increments are bounded by 3|h| sum_{j<=N} b^(2j/3), and the remaining increments by 4 sum_{j>N} b^(-j/3); both are O_b(|h|^(1/3)) uniformly in signs. The divergence of u and of u⊗u is zero distributionally because only the first component is nonzero and all fields are independent of x_1. Constant pressure solves the weak equation. Likewise the time derivative of kinetic energy and divergence of its flux vanish. For any smooth compact kernel φ_ℓ,

$$D_\ell[u](x)=\frac14\int_{\mathbb R^3}\partial_{r_1}\phi_\ell(r)(f(x_2+r_2)-f(x_2))^3\,dr=0$$

by integration in r_1. This is a pointwise zero at each scale, and applies without angular averaging.

Define S_3(h) as the normalized spatial average of (f(y+h)-f(y))³. Cubic Fourier resonances occur exclusively within a single scale. If the largest index J occurs just once, its frequency has absolute value >=b^J and the other two have total <=4 b^(J-1)<b^J. If it occurs twice, their sum is either zero (leaving a smaller nonzero frequency) or has absolute value >=b^J; neither can be canceled by the third. At one scale, put t=b^j h, x=b^j y+t/2. The increment is b^(-j/3)(A sin x+B cos 2x) where A=-2sin(t/2), B=2σ_j sin t. The only surviving cubic average is 3A²B times the mean of sin²x cos2x, which is -1/4. Uniform convergence justifies taking infinite sums. Therefore

$$S_3(h)=-6\sum_{j\ge1}\sigma_j b^{-j}\sin^2(b^jh/2)\sin(b^jh),$$
$$R(h)=\frac{S_3(h)}h=\sum_{j\ge1}\sigma_j K(b^jh),\qquad K(t)=-6\frac{\sin^2(t/2)\sin t}{t}.$$

Set K(0)=0. It is even and satisfies |K(t)|<=min(3t²/2,6/|t|). In particular R is bounded uniformly over h≠0 and all sign sequences by splitting the geometric series at b^j|h|≈1.

## 2. Failure of angular distribution convergence

**Theorem 1.** For σ_j=1, Q_ℓ has no distributional limit on S² as ℓ tends to zero.

At h_k=2π/b^k, all j>=k terms vanish, and earlier terms are nonpositive. The small-t bound gives

$$-\frac{6\pi^2}{b^2-1}\le R(h_k)\le0.$$

At h'_k=π/(2b^k), divisibility of b by four makes every j>k term vanish, the j=k term is -6/π, and all earlier terms are nonpositive. So R(h'_k)<=-6/π. For b=16 these intervals are disjoint. Exact subsequential limits are the absolutely convergent sums

$$\sum_{q\ge1}K(2\pi b^{-q}),\quad \sum_{q\ge0}K((\pi/2)b^{-q}),$$

numerically -0.2234441234 and -1.9243386380 at b=16. The analytic separation, not these approximations, proves the result.

Indeed Q_ℓ(ω)=ℓ^(-1)S_3(ℓω_2)e_1^⊗3. Critical Hölder continuity gives uniform boundedness and equicontinuity of order 1/3 on the sphere: each increment is O(ℓ^(1/3)), differences for two directions are O(ℓ^(1/3)|ω-ω'|^(1/3)), and |a³-b³|<=3 max(|a|,|b|)²|a-b|. By Arzelà–Ascoli distributional convergence would force all uniform subsequential limits to agree, contrary to their different values at e_2. This is an actual failure in distributions, not merely an exceptional ray.

## 3. Failure even of logarithmic scale averaging

**Theorem 2.** Define

$$\overline Q_N=\frac1{N\log b}\int_{b^{-N}}^1 Q_h\,\frac{dh}{h}.$$

For arbitrary signs we have the uniform sphere identity

$$\overline Q_N(\omega)= -\frac{3\log 2}{\log b}\left(\frac1N\sum_{j=1}^N\sigma_j\right)\omega_2e_1^{\otimes3}+O_b(N^{-1}).$$

For the scalar kernel,

$$\int_0^\infty K(t)\,\frac{dt}{t}=-3\int_0^\infty \frac{\sin t-\tfrac12\sin(2t)}{t^2}\,dt=-3\log2.$$

The first integral is absolutely convergent; integration by parts leads to the cosine Frullani integral. For rigor, exponential regularization gives integral of e^(-ηt)(cos t-cos 2t)/t equal to (1/2) log((η²+4)/(η²+1)), tending to log2. Conditional convergence of the undamped cosine integral by Dirichlet and Abel convergence justify this limit.

At e_2, substitute t=b^j h in the scale integral for R. For j<=N the errors from replacing [b^(j-N),b^j] by (0,infinity) are O(b^(2(j-N))+b^(-j)); summed errors are bounded independently of N. For j>N the entire integral is O(b^(-(j-N))), again bounded in sum. Therefore the stated identity holds at e_2.

Writing s=ω_2, Q_h(ω)=s R(h|s|)e_1^⊗3 by evenness of R. The logarithmic integration interval shifts by log|s|, so the difference from s times the e_2 average is O_b(|s log|s||/N), uniformly O_b(1/N); at s=0 both vanish. This proves the identity.

Choose signs constant on successive alternating blocks with endpoint N_k and N_(k-1)/N_k ->0. Their Cesàro means approach ±1 on alternating endpoints, so the angular scale averages have distinct uniform limits ±(3/4)ω_2 e_1^⊗3 when b=16. Indeed the signed means change by O(1/N), so their scalar cluster set is the full interval [-1,1], and the full corresponding interval of angular tensor limits occurs. For every prescribed signed density in [-1,1] a sign sequence with that limiting mean exists. All these solutions have **zero** energy anomaly. Logarithmic averaging cannot restore a unique complete angular defect.

## 4. A necessary condition for universally convergent anisotropic probes

Let T be a smooth Sym³(R³)-valued test field on S² and consider the scalar angular probe ∫_{S²} T(ω):Q_ℓ(ω) dω. For unit n,a with a⊥n, its ring average is

$$w_{n,a}(s)=\int_0^{2\pi}T(sn+\sqrt{1-s^2}e_\varphi):a^{\otimes3}\,d\varphi,$$

where e_φ runs around the transverse circle in n^⊥ and dω is the unnormalized area element.

**Theorem 3.** If the probe converges for every stationary critical Hölder weak Euler solution, then w_{n,a}(s)=w_{n,a}(-s) for all n,a,s. Equivalently, for every odd spherical harmonic degree L, the tensor-valued degree-L projection T_L satisfies

$$T_L(n):a^{\otimes3}=0\quad\text{whenever }a\perp n.$$

To prove the necessary condition suppose the odd part of w is nonzero; by continuity and density choose n parallel to an integer vector m with a perpendicular to it, and use u=a f(m·x), all σ=1. This is a torus shear; spatial averages over m·x agree with uniform circle averages. For ℓ_k=t/(|m|b^k), the probe limit is

$$\frac{-6|m|}{t}\int_{-1}^1 w(s)\sum_{q\in\mathbb Z}b^{-q}g(b^qts)\,ds,\qquad g(x)=\tfrac12\sin x-\tfrac14\sin2x.$$

Uniform convergence of this series in s follows from |g(x)|<=min(|x|³/4,1). After dividing out the fixed |m|, the q=0 term is M(t)=(-6/t)∫w(s)g(ts) ds. The total q<0 error is at most 3t²||w||_1/[2(b²-1)] and q>0 error at most 6||w||_1/[t(b-1)]. The Taylor coefficients of g are nonzero at every odd power >=3; the linear coefficient vanishes. If M vanished identically, all odd moments of degree >=3 would vanish. Polynomial density on [0,1] after substituting z=s² forces the integrable signed weight s³(w(s)-w(-s)) to vanish almost everywhere, contradiction. Select t with M(t) nonzero and t'>0 small with M(t') near zero. Choose b large enough divisible by four so both error bounds are less than one quarter of the separation. The two scale sequences give distinct limits. Therefore universal convergence implies the claimed ring symmetry.

Finally the azimuthal harmonic formula (Funk–Hecke) gives w(s)=2π sum_L P_L(s) T_L(n):a^⊗3 with Legendre P_L. Odd projections must vanish by orthogonality, and conversely their vanishing is equivalent to the ring symmetry. At each fixed n this means the homogeneous cubic polynomial in a is divisible by n·a. This theorem is necessary, not sufficient; the full class of probes with universally existing limits remains unclassified. Shear-null anisotropic probes are not automatically canonical; pressure-strain terms in componentwise energy transport are another serious obstacle.

## 5. Interpretation and literature firewall

For these shears, averages of (ω·δu)|δu|² and (ω·δu)³ vanish exactly under the reflection ω_1 -> -ω_1. Thus our examples do not challenge the radial 4/3 and 4/5 energy-flux laws or the fact that angular contractions can be canonical. The scalar energy defect is fixed by the Euler balance; simply retaining the whole raw tensor, even scale-averaged, cannot supply the missing canonical refinement. Any new rigidity law must quotient out at least this transverse sector or prove extra hypotheses on the flows, and cannot mistake loss of the full tensor limit for dissipation.

Closest established results:
- Duchon and Robert, [Inertial energy dissipation for weak solutions of incompressible Euler and Navier–Stokes equations](https://metaphor.ethz.ch/x/2025/fs/401-4444-25L/duchonrobert.pdf), gives the scalar defect.
- Eyink, [local 4/5 law](https://arxiv.org/abs/nlin/0208004); Novack, [deterministic scaling laws (2024)](https://iopscience.iop.org/article/10.1088/1361-6544/ad6057); [2025 helicity and MHD four-fifths laws](https://www.sciencedirect.com/science/article/abs/pii/S0167278925001344). Those contracted laws are distinct from complete angular convergence.
- Isett, [Onsager threshold proof](https://annals.math.princeton.edu/2018/188-3/p04), resolves above/below the exponent, not every endpoint statement. Cheskidov, [Hexagon:2612.03488v2, Dec.17 2026](https://hexagonmath.org/2612.03488v2), claims critical Besov dissipation for unforced Euler; its identifier is Hexagon, not arXiv. Our critical Hölder examples are conservative, and the full angular failure is independent of whether dissipative endpoint constructions are valid.
- De Rosa and Inversi et al., [Dissipation for codimension-one singular structures](https://edoc.unibas.ch/entities/publication/ffd9db27-43ee-4e3d-bdfd-4e6e114c173f), develops energy-conservation results from critical longitudinal increment assumptions; the present necessity theorem isolates which full angular tensor probes shear counterexamples can destroy.

The accompanying finite verification computes exact cubic Fourier products with rational complex coefficients, checks the two scale-separation inequalities with rational bounds on π, and checks sign-density and Gram calibrations. They are illustrations, not proofs of the infinite-dimensional limit estimates.

**Post-proof direction:** classify universal angular probes modulo divergence-null directions (the new shear condition is a necessary restriction); distinguish geometric tangent/rotation classes of conservative and dissipative cascades; incorporate pressure transport in possible tensor-valued defect balances. These are plausible future research directions, not a certified century-scale conjecture. This manuscript gives precise unconditional obstructions and makes no first-ever priority claim.
