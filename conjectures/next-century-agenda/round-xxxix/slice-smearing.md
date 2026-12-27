# Spatial-slice SU(N) smearing and a nondegenerate four-dimensional Gaussian benchmark

**Campaign V, Phase 3 / Gate 2.** Exact admissibility statements and a controlled surrogate, not a proof of four-dimensional interacting Wilson Yang–Mills PPCC.

## 1. An explicit spatial-only SU(N) smearing

On each Euclidean time slice independently, let U_e be the spatial link variables. For a spatial oriented link e=(x,x+a e_i), form the sum S_e(U) of the four spatial staples connecting its endpoints via the two other spatial axes, in both signs. (There are no temporal staples.) Set

    H_e = S_e U_e^*,
    Q_e = (H_e-H_e^*)/2 - tr_N((H_e-H_e^*)/2) I,
    dU_e/ds = Q_e U_e.

Here s is dimensionless flow time, tr_N=Tr/N, and the negatively oriented variable is defined as the inverse of the positively oriented variable. A fixed scalar normalization of Q can equivalently be absorbed into s.

The vector field is smooth on the compact finite product of SU(N) groups and hence has a globally defined solution. Q is anti-Hermitian and traceless, so

    d(U_e^*U_e)/ds=0,    d det U_e/ds=0.

If a gauge transformation sends U_e to g_x U_e g_y^*, then S_e transforms the same way, H_e and Q_e are conjugated by g_x, and uniqueness of the ODE proves covariance of the evolved link variables. Thus every spatial loop on the flowed slice is again an actual SU(N) holonomy, with exact inverse, concatenation and cyclic trace identities.

**OS support.** The flow on a slice is independent of every other Euclidean time slice. A flowed spatial observable at a strictly positive time is therefore measurable in the *original* positive-time algebra. Time reflection maps the slice recipe to the corresponding reflected recipe by uniqueness. The original reflection-positive lattice measure consequently supplies the usual OS positivity for these marks. This conclusion requires neither a new measure on flowed configurations nor an assertion that the flowed spatial fields are pointlike in space.

There is an important spatial localization cost. For an explicit k-step update, the support expands by at most O(k) lattice edges. For the continuous ODE on a finite spatial torus it is safe to take the whole slice as support: locality of the vector field does not imply compact support of its solution. The elementary influence estimate from Round XXXVIII,

    ||U_e(s)-V_e(s)|| <= 2 sum_{j>=R} (L D s)^j/j!,

for initial agreement within graph radius R, is uniform in N but does not give a useful fixed-physical-radius bound at s proportional to a^-2. It also does not give a uniform representation by elementary single-trace words with bounded weighted l1 norm. For PPCC, spatial support must be measured by the actual dependency envelope, not by the unflowed loop geometry. Using the full slice preserves time separation but forfeits spatial separation. A physical spatial localization theorem and an all-order weighted expansion remain additional gates.

For comparison, a rigorously admissible compact-support geometric smearing is obtained by assigning a finite family of coarse spatial path generators random rectangular detours within a fixed dyadic physical envelope, with common choices for inverse and concatenated words. Each realization is a *-homomorphic word substitution into actual SU(N) holonomies. Convex averaging gives positive trace states. If all resulting polygon recipes have uniformly bounded straight-run count and length, the weighted l1 estimate and compact-envelope PPCC extension of Round XXXVIII apply exactly. Such finite geometric averaging need not cure a perimeter divergence; it is not the same operation as a diffusive flow.

## 2. Spatial heat smoothing of a continuum Gaussian field

Work on R_t x R^3_x. For m>=0 and tau>0 let the covariance of the three spatial components be diagonal, with scalar covariance

    C_tau(t,x) = integral_{R^3} dp/(2pi)^3
                 exp(i p.x) exp(-2 tau |p|^2) exp(-omega_p |t|)/(2 omega_p),
    omega_p = sqrt(|p|^2+m^2).

Only spatial coordinates have been heat-smoothed. At each time the field is spatially smooth, and values on a polygonal curve are well defined. A further spatial ultraviolet regulator can be included by replacing 2 tau by 2 tau+a^2; all formulae and estimates below are uniform as a tends to zero.

For a real spatial line current J_gamma(p)=integral_gamma exp(i p.x) dx, set

    V_tau(t) = integral dp/(2pi)^3
               |J_gamma(p)|^2 exp(-2 tau |p|^2) exp(-omega_p |t|)/(2 omega_p).

This is exactly the covariance of the two line integrals along the same spatial loop at times 0 and t. Its diagonal value V_tau(0) is finite. For any nonzero simple loop, V_tau(t)>0 at every finite t.

### Concrete constants for a square

Take the positively oriented square [0,l]^2 x {0}, side l>0. Its first current component is

    J_1(p) = (exp(i p_1 l)-1)/(i p_1) * (1-exp(i p_2 l)).

On the rectangular momentum box p_1,p_2 in [1/l,2/l], p_3 in [0,1/l], let s_0=2 sin(1/2), Omega=sqrt(9/l^2+m^2). Then

    |J_1(p)| >= s_0^2 l/2,   omega_p <= Omega.

The box volume is l^-3. Consequently, for t>=0,

    V_tau(t) >= s_0^4 / [8(2pi)^3 l Omega]
                 * exp(-18 tau/l^2 - Omega t) > 0.       (1)

For an upper bound, |J_gamma|<=4l and omega_p>=|p|, so

    V_tau(0) <= 16 l^2 integral dp/(2pi)^3 exp(-2 tau |p|^2)/(2 |p|)
             = l^2/(pi^2 tau).                            (2)

The bound does not require either a nonzero mass or a temporal cutoff. The square is a finite-perimeter, four-run nondegenerate mark.

### Reflection positivity

For any positive-time scalar test combination, its reflected covariance has the representation

    integral dp/(2pi)^3 exp(-2 tau |p|^2)/(2 omega_p)
        | integral_{t>0} exp(-omega_p t) fhat(t,p) dt |^2 >= 0.

The same applies componentwise to real Gaussian linear combinations. Gaussian Wick expansion then yields reflection positivity of the corresponding cylindrical observable algebra. Spatial smoothing multiplies each spatial-momentum spectral density by a nonnegative factor and does not change temporal support.

This is sharply distinct from full Euclidean heat smoothing: Round XXXVIII's heat-smoothed OU counterexample gives a negative two-time reflection Gram determinant. In the present slice model no such temporal smearing is performed.

### Exact Abelian separated covariance

For X_0, X_t the two Gaussian line integrals, define W_s=exp(i g X_s). Write V=V_tau(0) and C=V_tau(t). Then

    E Re W_s = exp(-g^2 V/2),
    Cov(Re W_0,Re W_t) = exp(-g^2 V) [cosh(g^2 C)-1],
    Cov(Im W_0,Im W_t) = exp(-g^2 V) sinh(g^2 C).

For every g!=0 and finite t>0 these covariances are strictly positive. Formulae (1)–(2) provide explicit finite lower and upper controls. This benchmark has an actual finite ultraviolet limit at fixed tau, unlike an unsmeared four-dimensional line mark.

## 3. Traceless Gaussian matrix benchmark with genuine SU(N) group-valued marks

Replace the three real fields by traceless Hermitian matrix-valued Gaussian fields with covariance

    E A_{mu,ij}(t,x) A_{nu,kl}(s,y)
      = delta_{mu nu} C_tau(t-s,x-y)
        [N^-1 delta_{il}delta_{jk} - N^-2 delta_{ij}delta_{kl}].

This is a positive Gaussian covariance: equivalently use independent real Gaussian components in a Hilbert–Schmidt orthonormal basis of traceless Hermitian matrices, with coefficient covariance C_tau/N.

Define the spatial holonomy U_gamma(s) by the path-ordered exponential of i g A along gamma at time s. It is an actual SU(N) matrix, since the connection along the path is anti-Hermitian and traceless. Its trace marks are bounded, and OS positivity of the Gaussian cylinder algebra extends to these slice observables by bounded approximation of the ordered exponential.

This model is not a locally gauge-invariant interacting Yang–Mills law. It is a traceless Gaussian matrix surrogate with exact spatial-slice positivity and the pertinent large-color normalization.

### Planar connected covariance calculation

Let X_s=integral_gamma A(s,x). The second-degree term of the real normalized trace is

    Re tr_N U_gamma(s) = 1 - (g^2/2) tr_N X_s^2 + higher order terms.

Indeed, the trace of the quadratic path-ordered integral is half the unordered integral by cyclicity. The linear term vanishes by tracelessness.

Choose a Hilbert–Schmidt orthonormal real basis of traceless Hermitian matrices. Writing X_s in this basis, the N^2-1 Gaussian coordinate pairs have cross covariance C/N, where C=V_tau(t). The real Gaussian square covariance is twice the square of this cross covariance. It follows exactly that

    Cov(tr_N X_0^2,tr_N X_t^2)
      = 2 (1-N^-2) C^2/N^2.

Hence

    N^2 Cov(Re tr_N U_gamma(0),Re tr_N U_gamma(t))
      = (g^4/2)(1-N^-2) C^2 + O(g^6).                   (3)

The remainder in (3) is uniform in N and as the additional spatial cutoff a tends to zero. Here is a justification of this crucial color control. Expand both ordered exponentials into their ordered-simplex Dyson series. Wick pairings with no contraction between the two normalized traces cancel exactly in the covariance. For the U(N)-type covariance term, a connected pairing between two traces has the usual double-line power at most N^-2: thickening the pairing makes a connected ribbon surface with two labeled trace vertices, Euler characteristic at most two, and the two normalized traces contribute two further inverse powers of N. If a pairing uses any traceless-subtraction term, that term adds N^-2 instead of an ordinary contraction; the remaining contraction pattern, including these scalar insertions as deleted letters, has normalized power at most one. Thus every connected pairing is bounded by N^-2 times a constant raised to its degree. Equivalently, independent central Gaussian matrix components have scalar covariance of order N^-2, so such a scalar contraction already gives the needed suppression.

At total degree 2k there are at most (2k-1)!! pairings and at most 2^k choices of covariance terms. The two ordered-simplex integrations, summed over all degree splits, have total scalar volume bounded by (2 perimeter)^(2k)/(2k)!. The spatial covariance is uniformly bounded because tau>0. Thus the connected series after multiplication by N^2 is absolutely dominated by an exponential series in g^2. The odd total degrees vanish by Gaussianity. The remainder after total degree four is bounded by C_* |g|^6 for |g|<=1, uniformly in N,a. This proves (3), including the asserted uniform remainder.

For fixed t>0, the explicit positive lower bound (1) allows g small enough that the order-six remainder is less than one half the limiting leading term. In particular, as a tends to zero and N tends to infinity together, the normalized connected covariance has a strictly positive lower bound at this fixed t.

Existence of the joint planar limit follows by the same uniform Dyson domination: at each fixed polynomial degree the Wick double-line expansion has a limit, with the highest Euler-characteristic pairings surviving. The cutoff covariance converges uniformly on the fixed compact curves. This yields a positive tracial state, exact leading factorization, and a nonzero planar normalized separated covariance. The limiting one-loop scalar expectation is

    tau(U_gamma)=1-g^2 V/2+O(g^4),

so for small nonzero g the unitary is non-scalar in its tracial representation.

No interacting gauge-theory continuum claim is used.

## 4. Physical support and long-distance limits

The Gaussian spatial smoothing is noncompact in spatial dependence, even though its Euclidean time support is precisely one slice. Formula (1) demonstrates nontrivial separated covariance, not a PPCC theorem with arbitrary connected-support tree cost. For m>0 the Gaussian covariance has exponential time decay, while m=0 has no such positive spectral threshold. Neither choice proves confinement or a dynamically generated Yang–Mills mass gap.

A compactly supported spatial smoothing kernel could instead give finite spatial envelopes; positivity in time is still inherited by applying that fixed linear spatial operator to the original Gaussian field. Its momentum multiplier is the squared Fourier modulus of the smoothing kernel. The present explicit heat-kernel calculation was chosen for transparent positive constants, not to assert literal compact spatial support for it.

## 5. Matching and literature boundary

- Lüscher–Weisz, [Perturbative analysis of the gradient flow in non-abelian gauge theories](https://arxiv.org/abs/1101.0963), establish all-order perturbative finiteness after ordinary four-dimensional renormalization for the usual full Euclidean flow. That theorem is not a nonperturbative, uniform-color result for the spatial-only flow here.
- The [October 2026 Wilson Yang–Mills construction](https://github.com/yang-mills-group/OpenAI-YM-20261028) and [November 10 assessment](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf) concern a selected continuum reconstruction from renormalized local lattice insertions. They do not establish this spatial-holonomy mark matching or a simultaneous UV/large-N limit.
- The two-dimensional genuine heat-kernel gauge model in Round XXXVIII provides an independent exact continuum/matrix calibration, but its heat-kernel measure is not the four-dimensional weak-coupling Wilson measure.

**Gate verdict.** Slice-only SU(N) smearing is constructively defined and retains exact OS time support. The Gaussian benchmark proves finite perimeter at positive spatial smoothing, strictly positive separated covariance, and a genuine nontrivial positive continuum planar surrogate. What remains unproved is the uniform weighted representation/localization of the interacting flowed marks and their nontrivial simultaneous continuum planar limit along the PPCC trajectory. Neither a formal perturbative expansion nor a change of the geometric support label can fill those gaps.

## 6. Exact infinite spatial-lattice quadratic matching

The continuum benchmark above can also be reached directly with an exact time-discrete Gaussian lattice covariance. This supplies a cutoff check without relying on nonlinear perturbative convergence. Let a>0, p in [-pi/a,pi/a]^3, define

    p_hat_i=(2/a) sin(a p_i/2), omega_a²=|p_hat|²+m²,
    E_a=(2/a) arsinh(a omega_a/2).

The inverse of the one-dimensional temporal difference operator at fixed spatial momentum is

    integral_(-pi/a)^(pi/a) dp0/(2pi)
      exp(i p0 k a)/[(2/a sin(a p0/2))²+omega_a²]
    = exp(-|k| a E_a)/(omega_a sqrt(4+a² omega_a²)).

To verify it, multiply the resolvent by the symbol and Fourier transform: the sequence G_k solves (2+a² omega_a²)G_k-G_(k-1)-G_(k+1)=a delta_(k0). Its decaying solution is a constant times exp(-|k|a E_a), since 2 cosh(a E_a)=2+a² omega_a². At k=0 the constant is a/(2 sinh(a E_a))=1/(omega_a sqrt(4+a² omega_a²)). The zero momentum massless point is interpreted by the locally integrable limit.

At positive physical slice-flow time tau, apply the spatial multiplier exp(-tau |p_hat|²) to each line field; this is exactly the componentwise discrete spatial heat semigroup. A square with lattice-aligned physical side l, sampled at link midpoints, has current J_a(p)=a sum_edges e^(i p.mid) unit_tangent; it converges pointwise to the continuum line current, is bounded by 4l, and is transverse with respect to the discrete momenta (summing endpoint differences telescopes around the loop). So it is immaterial whether a longitudinal pure-gauge mode is removed before pairing. The resulting line covariance is

    V_(a,tau)(ka)=integral_BZ dp/(2pi)^3 |J_a(p)|²
       exp(-2tau |p_hat|²) exp(-|k|a E_a)/(omega_a sqrt(4+a² omega_a²)).

For |p_i|<=pi/a one has |p_hat_i|>=(2/pi)|p_i|. Hence the integrand, extended by zero to R³, is dominated by a constant times |p|^-1 exp(-8tau |p|²/pi²), integrable at zero and infinity, uniformly in a. If ka→t, it tends pointwise to the integrand of V_tau(t). Dominated convergence therefore proves the exact finite perimeter and positive separated covariance at the continuum Gaussian limit, for both massless and massive cases. In particular at fixed t the lattice covariance is strictly positive for sufficiently fine meshes. The temporal factor is a positive exponential for each momentum, so the exact lattice Gaussian model has reflection positivity for its slice algebra as well.

Applying the color basis square-moment formula of Section 3 on this lattice gives precisely g^4(1-N^-2)V_(a,tau)(ka)^2/2 for the scaled covariance of the quadratic real-trace approximation. Uniform pointwise covariance bounds on fixed positive tau also give the same weak-g uniform remainder for the full path-ordered Gaussian surrogate by the Dyson argument. This is a joint lattice/continuum and color calculation for the **quadratic benchmark**, at a fixed surrogate physical coupling g. Inserting a bare coupling tending to zero into this free benchmark instead would make its leading nontrivial covariance tend to zero; hence this calculation cannot be used to substitute a fixed renormalized coupling for the actual running interacting Wilson measure.

## 7. Linearization of the actual spatial staple map

The spatial lattice Gaussian multiplier just used is not an unrelated choice of time kernel. For U_e=exp(i X_e) infinitesimally near identity, the imaginary linear term of a spatial staple multiplied by U_e* is the sum of signed edge variables of a plaquette oriented with final edge -e. Summing the four staples gives -i(d*d X)_e, with d the spatial cellular curl and the adjoint taken in the oriented-edge counting metric. The traceless projection leaves this linear term unchanged. Hence the derivative of the staple ODE at the flat identity configuration is X'=-d*d X. In Fourier coordinates d is exterior multiplication by the spatial lattice momentum (up to harmless edge/face midpoint phases); on transverse 1-cochains d*d has eigenvalue a²|p_hat|² and vanishes on pure gradients. At dimensionless s=tau/a² the linearized map on closed loop line currents therefore has exactly the multiplier exp(-tau |p_hat|²) in Section 6. This is an exact statement about the derivative at the identity and the Gaussian benchmark. It is not a uniform assertion about Taylor remainders in the nonlinear Wilson dynamics or about the flow around arbitrary flat torus holonomies.
