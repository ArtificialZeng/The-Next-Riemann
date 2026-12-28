# Fixed-time orbital currents: Gaussian cutoff bounds and delocalized chirality collapse

Let X→M be the universal cover of a closed Riemannian manifold, Γ its deck group, and F a bounded fundamental domain. Let E be an equivariant Hermitian bundle, K_A(x,y):E_y→E_x an equivariant smoothing kernel, U_g(x):E_x→E_{gx} deck action, and define
$$a_A(g)=\int_F\mathrm{tr}(K_A(x,gx)U_g(x))\,dx.$$
For a conjugacy class C, define T_{C,R}(A)=Σ_{g∈C,|g|≤R}a_A(g), using a fixed finite generating set. The finite cutoff is unconditional; changing F may change individual terms and cutoffs. Full absolutely convergent class sums are traces as proved below; individual element orbitals need not be. For flat bundle representation ρ in a parallel gauge, choose deck convention such that U_g has factor ρ(g); the orbital gets weight Tr ρ(g). Opposite convention replaces g by g^{-1} throughout. Diagonal g=e gives rank, but off-identity generally does not.

## 1. Fixed-time weight threshold

For a lifted compact-base Laplace-type operator, Gaussian estimates of the heat kernel and its fixed finite spatial derivatives at t∈[a,b]⊂(0,∞) imply for suitable positive constants
$$|a_t(g)|\le C_{a,b}e^{-c_{a,b}|g|^2}.$$
Indeed bounded geometry gives off-diagonal Gaussian decay; Milnor–Švarc gives word length comparable to displacement d(x,gx) uniformly for x∈F. Finitely generated groups have at most exponential ball growth. For weights |w(g)|≤Ce^{A|g|^p}, the tail is bounded by
$$C'\sum_{n>R}\exp(hn+An^p-cn^2).$$
It converges with Gaussian tail for p<2, or p=2 and A<c; on each compact time interval. In particular **superexponential weights with exponent 1<p<2 still converge**. No conjugacy class of a finitely generated group has superexponential word growth; a purported such counterexample is impossible. Rapid decay of the group is not needed for this fixed-time assertion. For the scalar positive heat kernel there is also a fixed-time Gaussian lower bound on these bounded-geometry cocompact covers (e.g. chain uniform local lower bounds, splitting the time into comparable small pieces), of the form a_t(g)≥c_t e^{-C_t |g|²}. Thus positive scalar weights e^{A|g|^p} for p>2, A>0, diverge on every unbounded set since terms themselves diverge. At p=2 constants matter; this is not a universal time-uniform bound. These arguments concern fixed t, not time integration, K-theoretic extension, or arbitrary higher cocycles.

In a unit Euclidean torus of dimension d, a_t(m)=(4πt)^{-d/2}e^{−||m||²/(4t)}, m∈Z^d. For all-lattice weight e^{A||m||²} the absolute sum converges **iff A<1/(4t)**. At equality every term has the same magnitude; multiplying by a nontrivial flat unitary phase does not give absolute convergence or a well-defined unordered sum. For unitary characters χ_θ(m)=e^{2πi m·θ}, the twisted quotient spectrum is that of χ_{−θ} since n→−n sends |n+θ|² to |n−θ|². Individual signed-direction scalar orbitals distinguish them if the phase is not real. The unmarked Γ-trace is independent of θ. Full chirality on the flat form module has trace zero for every group element, because non-middle degrees are exchanged, and middle Hodge star pairs complements. Thus it annihilates all these ordinary orbital signals.

## 2. Full nonidentity chirality supertrace is zero at every time

**Theorem.** Let D be any equivariant lifted graded Dirac-type differential operator over a smooth closed base with compact fibers, τ a parallel grading with τD=−Dτ. For every nonidentity conjugacy class C of the free deck action,
$$T_C(\tau e^{-tD^2})=0\qquad(t>0),$$
where T_C is the full class sum (absolutely convergent at each t). No assembly, property RD, residual chain or large spectral gap is assumed.

Proof: the Gaussian bounds also hold for derivative smoothing kernels De^{-tD²/2}. For two Gaussian-decaying equivariant smoothing kernels A,B, cyclicity T_C(AB)=T_C(BA) follows by expanding the intermediate integration over hF, h∈Γ. Set y=hv with v∈F. Using equivariance of both kernels and cyclic fiber trace, the integrand becomes
$$\mathrm{tr}(K_B(v,u) K_A(u,g' v)U_{g'}(v)),\qquad u=h^{-1}g x,\quad g'=h^{-1}gh.$$
Here u∈qF, q=h^{-1}g. The map (g,h)↔(g',q) is a bijection on C×Γ, with h=q^{-1}g', g=q^{-1}g'q. All rearrangements are justified by the Gaussian product bound for distances d(x,hv) and d(hv,gx), hence a double Gaussian in word lengths |h|,|h^{-1}g|, summable against exponential counting. This proves cyclicity.

Put A=De^{-tD²/2}, B=τDe^{-tD²/2}. Then AB=−τD²e^{-tD²}, BA=+τD²e^{-tD²}, so cyclicity annihilates the class trace of the derivative of τe^{-tD²}. Differentiation under the sum follows from the same Gaussian derivative bounds locally uniformly at positive t. It is constant. A nonidentity deck displacement is uniformly bounded below by the positive compact injectivity-radius bound. At t↓0 the Gaussian estimates C t^{-N}exp(−d(x,gx)^2/(Ct)) combined with this lower bound, word-distance comparison and exponential counting yield a bound tending to zero. Thus constant zero.

For the signature operator the identity class equals sign(M) by the L²-index identity. Flat unitary twisting preserves the proof. A conjugacy-invariant weight admitting absolute sums cannot recover additional degree-zero signature information: sum class by class. This is a direct proof of the fixed-time free-action vanishing mechanism in delocalized index theory; compare [Lott, dg-ga/9612003](https://arxiv.org/abs/dg-ga/9612003). It says nothing about odd secondary eta invariants, arbitrary insertions, or higher cyclic pairings. Finite word cutoffs need not be cyclic. Since the full sum is zero, |T_{C,R}| is bounded by the omitted Gaussian tail, but this estimate is not uniform in t→∞.

## 3. Heisenberg and hyperbolic-product calibrations

Let Γ=⟨a,b,c central | [a,b]=c⟩ integer Heisenberg; use normal forms (x,y,z) with product (x+X,y+Y,z+Z+xY). Take a compact nilmanifold with a left-invariant metric, and product with a circle to reach dimension four. Central element c^m has word length comparable to √|m|: for m>0 put q=floor√m, s=m−q²≤2q; [a^q,b^q]c^s realizes it with length ≤6q. Conversely each length-L word has |z|≤L+L(L−1)/2 by summing horizontal increments, giving the lower bound. In the central scalar orbital coefficient a_t(c^m) fixed-time Gaussian estimates give two-sided bounds c_t e^{-C_t |m|}≤a_t≤C'_t e^{-c'_t |m|}. Positive central-coordinate weights e^{A|m|^p} converge for p<1, diverge for p>1. At p=1 the constants matter. This is consistent with word-length exponent two, but it disproves naively using Euclidean-coordinate powers on nilpotent group centers.

For integer q≥3, put ζ=e^{2πi/q}, Ue_j=ζ^j e_j, Ve_j=e_{j+1 mod q}. They generate an irreducible unitary representation ρ(a)=U,ρ(b)=V,ρ(c)=ζI, as [U,V]=ζI and the diagonal distinct eigenspaces are permuted transitively. The conjugate representation is antiunitarily isospectral for all ordinary twisted de Rham Laplacians. But Trρ(c^m)=qζ^m vs qζ^{−m}, distinct for m=1. The scalar orbital is strictly positive and detects them on the singleton central class; full class chirality vanishes for both. This is a genuine nonabelian mark obstruction, not a scalar-only artifact.

On a product of a closed hyperbolic surface and flat T², the scalar orbital a_t((g,m)) factors as a_t^Σ(g)(4πt)^{-1}e^{-||m||²/(4t)}; character phases on the torus similarly distinguish oriented ordinary orbitals with identical unsigned spectra, while full signature class sums vanish. Direct product trace superposition uses tensor heat kernels; the flat full chirality factor vanishes identically. The same fixed-time estimate holds on all listed rank-one hyperbolic symmetric spaces, with no use of explicit Plancherel formulas or class-count cancellation.

## 4. Exact noncyclic cutoff fake signal

A discrete equivariant model, not a geometric Dirac operator, displays the issue even with finite propagation. Let Γ=F(a,b), T=λ(a)+λ(ab) on ℓ²Γ, D=[[0,T*],[T,0]], τ=diag(1,−1). Then P=T*T=2I+λ(b)+λ(b^{-1}), Q=TT*=λ(a)Pλ(a)^{-1}. Hence τe^{-tD²}=diag(e^{-tP},−e^{-tQ}); full class coefficient sum cancels.

For cutoff radius one the identity coefficients cancel, while b and b^{-1} contribute each −e^{-2t}I_1(2t), where I_m(2t)=Σ_{j≥0}t^{2j+m}/(j!(j+m)!). Their conjugates aba^{-1},ab^{-1}a^{-1} of length three are omitted. Thus
$$\sum_{|g|≤1}\mathrm{tr}(\widehat{\tau e^{-tD²}}(g))=-2e^{-2t}I_1(2t)\ne0.$$
Indeed expansion of exp(−t(b+b^{-1})) yields coefficient (−1)^m I_{|m|}(2t). The example proves a spurious cutoff index can be nonzero for every t even when all exact class indices vanish. Discrete factorial tails here differ from the geometric Gaussian estimates; no geometric realization is claimed.

For genuine higher cocycle convergence and secondary eta distinctions see [Chen–Wang–Xie–Yu 1901.02378](https://arxiv.org/abs/1901.02378) and firewall.md.

## 5. Exact odd-dimensional secondary calibration: nonzero eta with zero signature

Take oriented S¹ of length one with lifted first-order self-adjoint D=−i∂_x on R. (This is its odd spin Dirac; no signature chirality in odd dimension.) For m∈Z\{0} a singleton deck class, kernel differentiation at (x,x+m) gives
$$T_m(De^{-tD²})=-\frac{i m}{2t}(4πt)^{-1/2}e^{-m²/(4t)}.$$
In the convention η_m=π^{-1/2}∫_0^∞t^{-1/2}T_m(De^{-tD²})dt, substitute u=m²/(4t) to get the exact nonzero value
$$η_m=-\frac{i}{πm}.$$
The identity component vanishes. Every fixed nonidentity class thus has a convergent delocalized eta despite the spectrum touching zero, but Σ_{m≠0}|η_m| diverges harmonically. Every finite-time weighted sum with bounded weights converges absolutely by Gaussian tails. This supplies a genuine compact-base distinction between fixed-time sum and global time-integrated sum; combining all singleton classes into one set is not claiming a single large conjugacy class of Z. The same calculation with circle length ℓ uses mℓ in the kernel and ℓ in the fundamental integral, giving precisely the same result. Flat character χ(m) multiplies the result by χ(m); opposite classes cancel without a mark but can be separated with a nontrivial character. This demonstrates why an odd-dimensional factor can carry secondary information even when no even signature term exists. For L² analytic torsion of closed hyperbolic 3-manifolds the classical value (Lück convention) −vol/(6π) is another established independent secondary example, not a new claim here. See [Lück's survey, §5.4](https://arxiv.org/abs/2102.04549).
