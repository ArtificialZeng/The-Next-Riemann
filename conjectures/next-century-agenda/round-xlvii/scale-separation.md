# Two independent scale obstructions: microscopic gaps and rare-block annealed diffusion

## 1. Mesoscopic smoothing does not determine microscopic statistics

The user's proposed lower smoothing scale η≥L^{-d+ε} contains L^ε expected eigenvalues. It is strictly larger than microscopic spacing L⁻ᵈ. Here is an exact countermodel to extracting a point-process law from a normalized leading mesoscopic resolvent estimate alone.

For N even, use a uniform clock spectrum x_j=(j+1/2)/N, j=0,…,N−1, and the paired spectrum y_{2k}=y_{2k+1}=(2k+1)/N, k=0,…,N/2−1. Their distribution functions differ by at most 1/N at every real x. One can remove exact degeneracy by replacing the two y values by (2k+1)/N±N⁻³; the same distribution bound holds. Thus the spectra can be totally simple. The unfolded clock gaps equal one; the paired gaps alternate 2/N² and 2−2/N² (or zero and two without the perturbation). Their limiting microscopic gap laws are different.

Writing m_ν(z)=∫(x−z)⁻¹dν for normalized empirical spectral measures, integration by parts gives for each k≥0,
$$
\eta^k|\partial_z^k(m_x-m_y)(E+i\eta)|
\le \frac{C_k}{N\eta},\qquad
C_k=(k+1)!\int_{\mathbb R}(1+t^2)^{-(k+2)/2}dt.
\tag{1}
$$
Indeed the derivative in z is k! times (x−z)^{−k−1}; integrate the signed CDF against its x-derivative and scale x−E=ηt. For k=0 the constant is π. The estimate is uniform over E and η. If N=L³, the difference goes to zero even for η=L^{-3+ε}, with every fixed scaled resolvent derivative. Conjugate both diagonal matrices by the same discrete Fourier matrix; **all** eigenvectors can be chosen with exact uniform mass and every diagonal resolvent equals m, including in the simple perturbation. Thus adding perfect diagonal delocalization and these leading smoothed laws does not determine microscopic spacing. These models are not local Anderson; the separation concerns the logical content of leading mesoscopic estimates. Microscopic universality in actual Anderson analysis requires additional comparison arguments (as in Yang–Yin's section 9), or explicitly microscopic multitrace information with sufficient precision.

Likewise the positive two-energy overlap measure at θ=φ,Q=I in [winding-flux](winding-flux.md) is diagonal and contains no two-level correlation other than its counting marginal. A richer law must retain both multi-trace and single-trace sectors. Merely naming them as different marginals does not create a nonconjunctive conjecture.

## 2. Stationary finite-range countermodel with linear annealed MSD and no diffusion

**Theorem.** There is a bounded stationary ergodic nearest-neighbor (but not iid constant-hopping Anderson) model on Z³ with pure-point spectrum and smooth averaged density of states, whose annealed point-source mean-square displacement satisfies c t≤M(t)≤C t for all sufficiently large t, yet whose quenched and annealed diffusive-rescaling laws both converge to δ₀.

Construction: on each one-dimensional x-axis row, independently partition Z into consecutive finite renewal blocks. Choose independent block sizes with p_m=C₀m⁻³ (m≥1). The mean μ=∑m p_m is finite. Use the stationary renewal law: the block containing 0 has the size-biased law q_m=m p_m/μ=C₁m⁻², and the origin is uniform among its m positions; the blocks extending left and right have the original iid law. This is stationary under translation along the row: shifting one step moves the uniform internal location to the next, and the probability of a boundary followed by a length-m block is p_m/μ, exactly the mass of any specified internal position of an m-block. The independent tails have the original renewal law, so the shifted marked partition has the same law. Independent copies on all (y,z) rows yield stationarity on Z³. The shift action in the transverse directions is a Bernoulli product shift and is ergodic: cylinder events sufficiently separated are independent, and approximation by cylinders gives mixing; full Z³ ergodicity follows.

Define H as unit hopping along internal x-edges of a block only, zero hopping between blocks or rows. Put a bounded iid smooth scalar potential offset on each block (one offset per entire block), independent of sizes, sampled from a smooth compactly supported probability density f. Operator norm is bounded by 2+||offset||∞. It is the direct orthogonal sum of finite path adjacency matrices plus scalars. Every realization has a complete eigenbasis of compactly supported vectors, so pure-point spectrum in the spectral-type sense. The averaged local DOS equals
$$
\sum_m q_m\frac1m\sum_{k=1}^m
f(E-2\cos(k\pi/(m+1)))\,dE .
$$
The average over the uniform internal location gives normalized path trace, and offset averaging convolves with f. The series converges in every differentiability norm by ∑q_m=1 and bounded derivatives of f. It is a smooth probability density, not almost-sure spectral absolute continuity.

### Upper bound

The displacement from the origin stays within its length-m block, hence the second moment is ≤m². Removing the scalar block offset changes only a global phase. The coordinate commutator of path adjacency has norm ≤2 (each row/column sum ≤2), so Duhamel from δ₀ yields a second moment ≤4t². Consequently
$$ M(t)\le C_1\sum_{m\ge1}m^{-2}\min(m^2,4t^2)\le C t $$
for t≥1, splitting at m≈2t. This calculation shows a linear annealed moment does not require delocalized states.

### Lower bound

Fix a large numerical K (e.g. 64). The event that m≥4⌈Kt⌉ and the origin has distance at least ⌈Kt⌉ from both endpoints has probability ≥½∑_{m≥4⌈Kt⌉} q_m≥c'/t by the integral test. On this event the finite adjacency and infinite clean line adjacency have equal powers on δ₀ up to order ⌈Kt⌉−1, when we identify the finite path with its corresponding interval of the infinite line. Their time-evolved vector difference in ℓ² norm is at most
$$ 2\sum_{n\ge\lceil Kt\rceil}\frac{(2t)^n}{n!}\le C_K e^{-c_Kt}, $$
since both operator norms are ≤2, n!≥(n/e)^n and for the tail the successive ratio is at most 2/K.

The infinite line walk has second moment exactly 2t², from [current-tauberian](current-tauberian.md). Its weighted tail outside radius R=⌊Kt/2⌋ has ℓ² norm ≤∑_{n>R} n(2t)^n/n!: each n-th power is supported in |x|≤n, and has norm ≤2^n. This also tends to zero exponentially. The weighted norm of the difference of finite and free states restricted to |x|≤R is bounded by R C_K exp(−c_Kt). Thus for all sufficiently large t, uniformly on the event, the finite walk has second moment ≥t². Multiplying by event probability proves M(t)≥ct.

### Diffusive scaling and current comparison

For almost every realization the origin block is finite and hence the position measure rescaled by √t converges to δ₀. For any bounded continuous test the annealed convergence follows by dominated convergence. Thus this is **not** a heat limit, although annealed MSD has exactly linear order, averaged DOS is smooth, and there is no ballistic coefficient. The phenomenon is loss of uniform integrability: rare ballistic-size blocks carry the moment. No allegation is made that the same occurs for fixed iid unit hopping Anderson; block-correlated disorder and deleted bonds are essential to this countermodel. It proves that second moment and spectral-type marginals require additional input to yield the open spatial heat law.

The actual Anderson target should therefore control energy-filtered spatial two-resolvent distributions and tails along with the positive two-energy current. Fixed weak λ, (t\to\infty) (or η↓0) must not be replaced by a joint λ↓0 kinetic limit. A universal conductance fluctuation law also needs a conductance definition (e.g. specified positive Kubo regularization or lead geometry), a normalization, and the GOE–GUE crossover scale, not a sum of signed curvatures.

## 3. Sharp upgrade: an exact nonzero linear coefficient, not just comparability

In the very same renewal model, the mean-square displacement has the following **exact** limit:
$$
\boxed{\lim_{t\to\infty}\frac{M(t)}t
=\frac{28\zeta(3)}{\pi^3\zeta(2)}=\frac{168\zeta(3)}{\pi^5}>0.}
\tag{2}
$$
In particular even the existence of a finite positive regularized current limit in [current-tauberian](current-tauberian.md) is compatible with pure-point spectrum and the trivial heat-scale position law δ₀. This is a sharper anti-collapse counterexample than mere upper/lower linear estimates.

**Proof.** In an m-site block put n=m+1 and X=diag(1,…,m). The normalized eigenvectors of the adjacency are
$$ u_j(x)=\sqrt{2/n}\sin(\pi jx/n),\quad E_j=2\cos(\pi j/n),\quad 1\le j,x\le n-1.$$
These follow from the sine addition formula and the finite cosine sum; orthogonality also follows from distinct eigenvalues and the normalization from ∑sin²=n/2. Averaging the initial position uniformly in the block gives
$$ M_m(t)=\frac1m||[X,e^{-itH_m}]||_{HS}^2
=\frac4m\sum_{j,k=1}^m |X_{jk}|^2\sin^2(t(E_j-E_k)/2).\tag{3} $$
Indeed in the site basis the commutator is the displacement times the propagator matrix element; diagonalization gives the second equality. The scalar offset in the block cancels out.

For j≠k let S_l=∑_{x=1}^{n−1}x cos(π lx/n). The geometric-series derivative at z=exp(iπl/n), z^n=(−1)^l, gives S_l=−n/2 for nonzero even l with |l|<2n, and
$$ S_l=n/2-1/(2\sin^2(\pi l/(2n))) $$
for odd l. For example, double the real part of the complex sum
z(1−n z^{n−1}+(n−1)z^n)/(1−z)^2, using Re(1/(1−z))=1/2 and z/(1−z)^2=−1/(4 sin²(arg z/2)). From the product-to-sum identity, X_{jk}=(S_{j-k}−S_{j+k})/n. It is zero for distinct j,k of like parity, while for opposite parity
$$
X_{jk}=\frac1{2n}\left(\csc^2\frac{\pi(j+k)}{2n}
-\csc^2\frac{\pi(j-k)}{2n}\right).\tag{4}
$$
Write k=j+l. Since |l|≤j+k≤2n−|l|, the first cosecant-squared is no larger than the second. Also sin(π|l|/(2n))≥|l|/n by concavity on [0,π/2]. Hence |X_{j,j+l}|/n≤1/(2l²), uniformly in j, n and nonzero l. For fixed odd l and j/n→u∈(0,1) as n→∞, (4) gives
$$ X_{j,j+l}/n\to-2/(\pi^2 l^2),\qquad n(E_{j+l}-E_j)\to-2\pi l\sin(\pi u).$$
For t=nτ, using (3) and Riemann sums over j yields the limit
$$
\frac{M_m(n\tau)}{n^2}\longrightarrow
A(\tau)=\frac{16}{\pi^4}\sum_{\substack{l\in\mathbb Z\setminus\{0\}\\ l\text{ odd}}}
\frac1{l^4}\int_0^1\sin^2(\pi l\tau\sin(\pi u))du.\tag{5}
$$
The convergence is uniform for τ in every compact subset of [0,∞): for fixed l and u staying away from the endpoints, both approximations above are uniform, and the integrand is uniformly continuous in (τ,u) on compacts. The endpoint proportion can be made arbitrarily small using the uniform bound |X_{j,j+l}|/n≤1/(2l²). The tail in l is bounded by ∑_{|l|>K}l⁻⁴ independently of n,τ. Thus removing the endpoint and l cutoffs proves uniform convergence.

Now q_m=m⁻²/ζ(2). For any 0<δ<R<∞, sum over δt≤m≤Rt:
$$
\frac1t\sum_{\delta t\le m\le Rt}\frac{M_m(t)}{m^2}
\longrightarrow \int_\delta^R A(1/y)dy.
$$
Indeed n/m→1 uniformly in this range, τ=t/n lies in a fixed compact subset of (0,∞), and (5) makes this an ordinary Riemann sum. Outside the range use M_m(t)/m²≤min(1,4t²/m²) as in §2. The normalized small-m tail is ≤δ, and the large-m tail is O(1/R). Let δ↓0 and R↑∞. This proves
$$ \lim_{t\to\infty}\frac{M(t)}t=\zeta(2)^{-1}\int_0^\infty A(1/y)dy. $$
All terms nonnegative, so Tonelli allows integrating (5) term by term. The elementary identity ∫₀∞sin²(c/y)dy=π|c|/2 follows by substitution and Plancherel applied to the indicator of an interval (equivalently ∫₀∞sin² v/v² dv=π/2). Therefore
$$
\int_0^\infty\int_0^1\sin^2(\pi l\sin(\pi u)/y)du\,dy
=(\pi/2)\pi|l|\int_0^1\sin(\pi u)du=\pi|l|.
$$
Summing gives (16/π³)·2(1−2⁻³)ζ(3)=28ζ(3)/π³. This proves (2).

The theorem illustrates that positive second-moment and current limits (including their exact convergence) do not imply the heat kernel without the spatial kernel tests of [current-tauberian](current-tauberian.md) §3. It deliberately uses a correlated, cut-bond stationary model rather than claiming a counterexample in the iid metallic Anderson ensemble.

## 4. Cubic-symmetric strengthening

The one-dimensional row construction can be made exactly cubic-symmetric without sacrificing the explicit coefficient. Independently sample three stationary renewal grids, one along each coordinate axis, with the same gap law p_m=m⁻³/ζ(3). Their Cartesian product partitions Z³ into finite boxes; keep unit hopping inside each box and cut all hopping across its faces. Assign an independent smooth bounded scalar offset to each box (equivalently use an iid site offset at the lexicographically lowest vertex of the box). The law of the marked boxes is invariant under translations, coordinate permutations and coordinate reversals: reversal preserves the iid left/right renewal structure around the size-biased uniform origin. The scalar marks are conditionally iid.

The stationary renewal shift is ergodic. To see this, an invariant event restricted to the positive-probability set where 0 is a renewal boundary is invariant under the return map to the next boundary; there the bi-infinite gap sequence has the iid shift law, which is ergodic by cylinder approximation. Saturating the boundary set by translations has probability one, so the invariant event is trivial. The product of the three independent grids is ergodic for the Z³ coordinate action: successively invariance in each coordinate removes dependence on that coordinate's grid by Fubini and ergodicity. Adding the independent iid site-mark field preserves ergodicity. One elementary argument is to use the mean ergodic theorem on product cylinder functions: for a centered mark cylinder, its translates under sufficiently separated group elements have zero mutual covariance, so averaging its product with any bounded grid function over Følner boxes has L² norm tending to zero. For the constant mark component the grid averages converge by the preceding ergodicity. Cylinder density gives ergodicity for the product, and taking box marks is an equivariant factor.

In a box of side lengths m₁,m₂,m₃ the Hamiltonian is the sum of the three commuting factor adjacencies plus the scalar offset. The propagator is the tensor product of the three one-dimensional propagators up to a phase. Thus the coordinate-specific expected variance equals the same M(t) in §3, and the total is exactly 3 M(t). Consequently
$$
\lim_{t\to\infty} \frac{\mathbb E|X(t)|^2}{t}
=\frac{504\zeta(3)}{\pi^5},
$$
with each coordinate contributing 168ζ(3)/π⁵ and cross covariance of the ensemble zero by reflection symmetry. Every sample still has a pure-point eigenbasis and a finite origin box, so the heat scaling law is δ₀. Averaging the iid block scalar offset gives a smooth DOS, as the finite product-spectrum probability measure convolved with f. The exact linear coefficient holds in a stationary cubic-symmetric nearest-neighbor hopping model. Isotropy of second moments does not repair the missing tails.
