# Spectral-convolution obstructions and exact conditional Gaussianity for monochromatic waves

**Status:** unconditional theorems under the expressly stated extra hypotheses. They do not settle whether every isotropic translation-ergodic planar monochromatic Helmholtz field of finite variance is Gaussian. The planar fourth-Wick identity from the previous round is used as an established portfolio lemma where indicated.

Throughout, d≥2, Fourier characters are $e^{i x\cdot\xi}$, and the frequency shell is the unit sphere S. A random Helmholtz field means a real stationary random smooth solution of $(\Delta+1)u=0$ with finite second moment. Rotational invariance and unit variance imply the covariance
$$
C(x)=\int_S e^{i x\cdot\xi}\,d\sigma(\xi)
$$
where σ is uniform probability surface measure, by the spectral theorem, the equation, and rotation invariance. The same assumptions imply zero mean (a spatially constant stationary mean solves the equation only if zero).

## 1. A geometric measure lemma for arbitrary nonatomic spectral measures

**Theorem 1.** If μ and ν are finite nonatomic Borel measures on $\mathbb R^d$, then the restriction of their convolution to S is singular with respect to surface measure σ:
$$
(\mu*\nu)|_S \perp \sigma .
$$
For d=2 or 3 there is the stronger assertion $(\mu*\nu)(S)=0$. No isotropy or absolute continuity of μ or ν is assumed.

**Proof.** Lift x to $L(x)=(x,|x|^2,1)\in\mathbb R^{d+2}$. The resonance equation becomes linear in the lifted x:
$$
|x+y|^2=1\quad\Longleftrightarrow\quad
L(x)\cdot(2y,1,|y|^2-1)=0.
$$

We use a simple finite-dimensional decomposition of any finite measure on a vector space. First remove the union of all zero-dimensional subspaces of positive mass, then the union of all one-dimensional subspaces of positive mass in the residual measure, and continue by ascending dimension. At stage k, distinct k-dimensional subspaces intersect in a lower-dimensional space of residual mass zero. Their positive-mass members are therefore countable (in a finite measure space, an essentially disjoint family of positive-mass sets is countable). Restrict to each of those members and remove them before the next stage. The top-dimensional remaining measure is also included. This decomposes the original measure as a countable sum of finite measures, each carried by some linear space V and assigning zero mass to every proper linear subspace of its own V. The choices of carriers need not be canonical.

Apply this to the pushforward of μ by L to obtain components μ_V in x-space. For any fixed y, the resonance equation either holds μ_V-almost everywhere, if its linear form annihilates V, or has μ_V-measure zero, because its intersection with V is a proper subspace. The set
$$
B_V=\{y:(2y,1,|y|^2-1)\in V^\perp\}
$$
is closed. Consequently the restriction of μ×ν to the resonance equation is the countable sum of product measures $\mu_V\times(\nu|_{B_V})$. Only blocks of positive mass need be considered.

For a nonzero block, let X and Y be the closed supports of the two measures. Continuity and the support property give $|x+y|=1$ for every x∈X and y∈Y. Taking the alternating difference of four squared-norm equations gives
$$
(x-x')\cdot(y-y')=0
\qquad (x,x'\in X,\ y,y'\in Y).
$$
Hence the difference spans U=span(X−X) and W=span(Y−Y) are orthogonal. Since the measures are nonatomic, each support is non-singleton and each span has positive dimension. Choose x₀,y₀ and decompose their sum into U, W and the perpendicular remainder. Write $c=x_0+y_0=c_U+c_W+c_\perp$. The resonance equation becomes
$$
|c_U+x-x_0|^2+|c_W+y-y_0|^2+|c_\perp|^2=1
$$
for every pair. Varying x and y independently shows that the first two squared norms are separately constant, each strictly positive because the corresponding support is non-singleton. Thus the sum support lies in a fixed translate of a product of positive-radius spheres in U and W. Its Hausdorff dimension is at most
$$
(\dim U-1)+(\dim W-1)\le d-2.
$$
It has zero (d−1)-dimensional surface measure on S. There are only countably many blocks, hence their pushforward under addition is σ-singular. This proves the theorem.

For a nonatomic measure on a positive-radius sphere in a linear space, that space must have dimension at least two (the one-dimensional sphere has just two points). Thus each of U and W has dimension at least two, ruling out all nonzero blocks when d≤3. An alternative short proof in d=2 is that distinct translates of a circle meet in at most two points. For a nonatomic ν, the set of circle centers x for which ν(S−x)>0 is therefore countable, and its μ-measure is zero.

**Corollary 1.1.** For any finite nonatomic μ and every integer n≥2, $\mu^{*n}|_S\perp\sigma$. Indeed convolutions of a nonatomic measure with any finite measure are nonatomic, so apply Theorem 1 to μ and $\mu^{*(n-1)}$. In dimensions two and three these higher convolutions assign zero mass to S itself.

**Sharp scope.** In dimension at least four, one cannot replace singularity by zero total mass for general nonatomic measures: choose uniform measures on positive-radius circles in two orthogonal planes with squared radii summing to one. Their convolution is carried on the unit sphere, but on a two-dimensional product torus, surface-singular in the ambient sphere. The theorem's singularity assertion is exactly what is needed for isotropic output.

## 2. Gaussian-factor rigidity, with arbitrary anisotropic input

**Theorem 2.** Let an ergodic measure-preserving $\mathbb R^d$ action be a Gaussian action on a standard probability space, with arbitrary first-chaos spectral type and arbitrary countable spectral multiplicity. Suppose a real square-integrable observable F has translates $u(x)=F\circ T_x$ which form an isotropic monochromatic Helmholtz field. Then the field is Gaussian. With unit variance its law is precisely the Berry Gaussian random wave.

**Proof.** Let H be the real first Gaussian chaos. The Gaussian Fock decomposition is
$$
L^2(\Omega)=\mathbb R\oplus\bigoplus_{n\ge1}H^{\odot n},
$$
with its complexification understood for spectral analysis. The translation representation on the n-th chaos is the symmetric n-fold tensor power of the first-chaos representation. If μ is a finite measure of maximal spectral type on H, the spectral measure of any vector in the n-th chaos is absolutely continuous with respect to $\mu^{*n}$. This follows directly by diagonalizing the commuting first-chaos unitaries through their joint spectral measures, and restricting the tensor product to its symmetric subspace. It does not depend on finite spectral multiplicity.

Ergodicity makes μ nonatomic. Indeed an atom would yield a nonzero complex first-chaos eigenvector Z for translations, with $Z\circ T_x=e^{i x\cdot\xi}Z$. Its modulus would be a translation-invariant random variable. A nonzero centered complex Gaussian vector has nonconstant modulus, contradicting ergodicity.

Let P_n be the orthogonal projection to the n-th chaos; these projections commute with translations. The scalar spectral measure of F equals the sum of those of P_nF, because different chaoses are orthogonal invariant subspaces. In particular every projection's positive spectral measure is dominated by that of F. By the Helmholtz equation and isotropy, the latter measure is a multiple of σ on S. For n≥2, Corollary 1.1 shows that a measure simultaneously dominated by σ and absolutely continuous relative to $\mu^{*n}$ must vanish. Thus P_nF=0 for n≥2. The constant component is also zero because the frequency shell excludes zero. Therefore F is in H. Every finite real linear combination of its translates is a first-chaos vector, hence Gaussian. This proves the entire law assertion.

This result includes, for example, any square-integrable measurable equivariant factor of a stationary ergodic Gaussian random field, whether the transforming functional is local or nonlocal, linear or nonlinear. The input need not be isotropic, monochromatic, or have an absolutely continuous spectrum. A nonGaussian counterexample to the full isotropic ergodic Helmholtz Gaussianity question cannot be produced as such a Gaussian factor.

## 3. Poisson-factor obstruction and infinite divisibility in the plane

Consider a Poisson suspension over a standard σ-finite measure-preserving $\mathbb R^d$ action on $(X,m)$. Its first Poisson chaos is isometric to $L^2(X,m)$ through compensated stochastic integration. The full Poisson Fock representation has the same tensor-convolution spectral description as above (see E. Roy, [Poisson suspensions and infinite ergodic theory](https://arxiv.org/abs/0801.2667), ETDS, 2009, for the standard theory).

If the Poisson suspension is ergodic, the base L² action has no atoms in its spectral type. For if it had an eigenfunction g, then |g| would be invariant and some level band of positive finite measure would exist by square-integrability. The number of Poisson atoms in that invariant set would be a nonconstant invariant random variable, contrary to ergodicity.

Consequently Theorem 1 and the Fock argument show that **every isotropic square-integrable Helmholtz observable of an ergodic Poisson suspension lies in its first Poisson chaos**, in all dimensions d≥2. In dimensions above two this does not by itself rule out a nonGaussian first-chaos example.

In d=2, invoke the planar fourth-Wick identity established in the previous round: any translation-ergodic isotropic planar monochromatic law of finite fourth moment has Gaussian fourth moments. A nonzero compensated Poisson integral I₁(g) of finite fourth moment cannot have this property. Its fourth cumulant is
$$
\kappa_4(I_1(g))=\int_X g^4\,dm>0
$$
for nonzero g. The formula follows from the Lévy–Khintchine exponent of the compensated Poisson integral, or by approximation by simple functions; finiteness of the fourth moment gives the needed fourth integrability of its Lévy measure. Thus:

**Theorem 3.** In the plane, no nonzero finite-fourth-moment isotropic monochromatic field can be an observable of an ergodic Poisson suspension.

There is also a direct infinitely divisible version, which does not require the field to be a Poisson factor.

**Theorem 4.** A translation-ergodic isotropic real planar monochromatic field with finite fourth moment and infinitely divisible finite-dimensional laws is necessarily Gaussian.

For any finite real linear combination Y of field values, its fourth moment is Gaussian by planar Wick, so its fourth cumulant is zero. Its infinitely divisible law has a Lévy measure Λ with
$$
\kappa_4(Y)=\int_{\mathbb R} y^4\,d\Lambda(y).
$$
The integrand is nonnegative, so Λ=0 and the law is Gaussian by Lévy–Khintchine. Cramér–Wold gives joint Gaussianity. The nonzero covariance is fixed by isotropy as above.

These two conclusions are finite-fourth-moment theorems. Neither asserts what happens for infinitely divisible laws with only finite variance; the latter case is not settled by the cumulant argument.

### Independent constructions and perturbation firewall

Distinct translation-ergodic invariant probability laws on the same standard field space are mutually singular. One direct proof chooses a bounded measurable statistic whose expectations under the laws differ; the pointwise ergodic theorem along a tempered ball or cube Følner sequence gives disjoint invariant sets of typical empirical averages. In particular, a stationary nonGaussian translation-ergodic law cannot be obtained by a nontrivial Radon–Nikodym tilt of the stationary Berry law. Even without ergodicity of the proposed tilt, any invariant probability absolutely continuous relative to an ergodic Berry law equals it, since its density is invariant and thus constant. This observation blocks density-perturbation constructions; it does not block singular changes of law.

## 4. A sharp deterministic clustering criterion for the cumulant route

**Lemma 5.** If a classical entire Helmholtz solution v in $\mathbb R^d$, real or complex, satisfies
$$
\int_{B_R}|v(x)|^2\,dx=o(R),
$$
then v=0.

Expand its angular dependence in an orthonormal basis of spherical harmonics. Regularity at the origin and the radial Helmholtz ordinary differential equation give radial coefficients
$$
a_{\ell,j}\,r^{-(d-2)/2}J_{\ell+(d-2)/2}(r).
$$
If any coefficient is nonzero, Parseval on each sphere makes its nonnegative contribution to the ball integral at least
$$
|a_{\ell,j}|^2\int_0^R r J_{\ell+(d-2)/2}(r)^2\,dr.
$$
For fixed order ν, standard Bessel asymptotics give
$$
\int_0^R rJ_\nu(r)^2\,dr=R/\pi+o(R)
$$
(by integrating the leading squared cosine asymptotic, or the exact Bessel integral identity). This contradicts the small-o hypothesis. This is the familiar Rellich/Agmon–Hörmander uniqueness threshold, here with an elementary entire-solution proof.

**Theorem 6.** Suppose a stationary Helmholtz field has finite moments of all orders, and for each integer m≥3 and every fixed tuple of its other m−1 arguments, its joint cumulant satisfies the critical clustering estimate
$$
\int_{B_R}|\kappa_m(u(x),u(x_2),\ldots,u(x_m))|^2\,dx=o(R).
$$
Then the field is Gaussian, in every dimension d≥2. No separate ergodicity assumption is needed.

For fixed other arguments, the relevant cumulant is a (distributional) entire Helmholtz solution in x. To see this, write the cumulant as the finite moment-partition formula. In each summand the block containing x is linear in u(x); testing against $(\Delta+1)\phi(x)$ and using the pathwise equation and Fubini gives zero. Stationarity and the moment bounds justify the interchange on compact support by Hölder. The remaining factors are constants in x. All moments are locally continuous by sample continuity and uniform higher moment bounds; elliptic regularity also gives smoothness of the resulting solution. Lemma 5 then makes every cumulant of order at least three vanish. Gaussian moments determine the one-dimensional laws of every linear combination (for instance by Carleman's criterion). Cramér–Wold proves the joint Gaussian assertion.

A sufficient pointwise version, uniformly in direction for each fixed remaining tuple, is
$$
\kappa_m(u(x),u(x_2),\ldots)=o(|x|^{-(d-1)/2}).
$$
Integrating the squared bound against radial volume gives o(R). This is much weaker than assuming global L² integrability of the cumulants, but substantially stronger than merely tending to zero. Ordinary translation ergodicity and qualitative mixing do not supply this critical rate.

### Why small-o cannot be replaced by big-O in the stationary class

Let G be the unit-variance isotropic Gaussian wave and A an independent positive bounded nonconstant amplitude with E[A²]=1. Put u=AG. This is stationary, isotropic, monochromatic, and has all moments; it is not translation ergodic, because the empirical mean energy recovers A².

Its fourth cumulant with three arguments coincident is
$$
\kappa_4(u(x),u(0),u(0),u(0))=3\operatorname{Var}(A^2)C(x),
$$
where C is the Berry covariance. This is nonzero and has precisely order-R ball-square energy asymptotics by Lemma 5's Bessel computation. More generally, each joint moment in x is a finite linear combination of terms C(x−x_j) by conditional Gaussian Wick expansion, and hence so is each higher cumulant, with the other arguments fixed. All those functions have ball-square energy O(R), but the field is nonGaussian. Thus the strict small-o rate in Theorem 6 is sharp among stationary isotropic laws. Whether extra ergodicity forces that rate remains unknown; the scale mixture is not presented as an ergodic counterexample.

## 5. Current literature firewall: spherical diffraction is not an ergodic law

M. Baake, E. R. Korfanty and J. Mazáč, [A note on measures whose diffraction is concentrated on a single sphere](https://arxiv.org/html/2510.19038v2), *Letters in Mathematical Physics* 116 (2026), 48, Theorem 1, proves that the deterministic bounded function $g(x)=\exp(2\pi i r|x|)$ has uniform spherical diffraction. That result concerns its averaged autocorrelation, not a translation-ergodic local Helmholtz probability law.

Here is an elementary check of the distinction. Choose a uniform random center X_R in the radius-R ball. For bounded x,
$$
|X_R+x|=|X_R|+(X_R/|X_R|)\cdot x+O(|x|^2/|X_R|),
$$
uniformly on bounded x-sets whenever |X_R| is large. The radius tends to infinity in probability, the direction is uniform and independent of radius, and the radial phase $2\pi r |X_R|$ modulo $2\pi$ tends to Haar: for every nonzero integer j its Fourier coefficient is a normalized radial integral of $\exp(2\pi i j r\rho)\rho^{d-1}$, which tends to zero by integration by parts. Thus the translated local law converges to
$$
\exp(i(\Phi+2\pi r\Theta\cdot x)),
$$
with independent uniform direction Θ and phase Φ. For the real normalized wave use the real part times $\sqrt2$. This has the correct uniform-shell covariance. It solves the limiting Helmholtz equation. But its unoriented direction (or directed direction in the complex case) is recoverable from the field, measurable and unchanged under every translation, so the law is not translation ergodic. For instance the complex field has $\nabla g/(2\pi i r g)=\Theta$, and a real plane wave's Hessian at any nonzero value recovers the rank-one projector $\Theta\Theta^T$. The original deterministic radial wave itself does not solve the exact constant-frequency Helmholtz equation globally; away from the origin its radial Laplacian has the additional $(d-1)/|x|$ term.

Accordingly the recent diffraction construction is a genuine isotropic spectral calibration, not a counterexample to Gaussianity under translation ergodicity. The Gaussian-factor, Poisson/ID and clustering results here are distinct from that construction.

Other relevant sources:
* [A relation between two different formulations of the Berry's conjecture](https://arxiv.org/abs/2305.14906), on local weak and Benjamini–Schramm formulations and use of translation ergodicity of the Gaussian wave.
* [Local weak limits of Laplace eigenfunctions](https://arxiv.org/abs/1712.03431), on deterministic eigenfunction sequences and local random-wave limits.
* E. Roy, [Poisson suspensions and infinite ergodic theory](https://arxiv.org/abs/0801.2667), on the Poisson Fock spectral framework, and Y. A. Rozanov, [Some characteristic properties of Gaussian stochastic processes](https://doi.org/10.1137/1109053), on Gaussianity under much stronger spherical invariance of linear observables. Spatial rotation invariance is not spherical invariance in the entire observable Hilbert space.

The unresolved central question after these tests concerns genuinely singular nonGaussian ergodic laws outside Gaussian systems and, in finite fourth moment in the plane, outside infinitely divisible laws. Neither the resonance analysis nor any reference above resolves their existence in general.
