# Signed great-circle moments: a quartic calibration budget on spherical disks

The following construction improves the quadratic radial-chart bound from Round XXXV without assuming any filling conjecture. It does not show that the infimum is one. All distances on the cap are intrinsic Riemannian distances. Let C_r={x∈S²:d(x,o)≤r}, o=(0,0,1), 0<r<π/2, and J(x)(b)=d(x,b) for b∈∂C_r. Write d_cal for the all-Riemannian-2-probe Jacobian budget of the original axiom.

**Theorem.** Set s=sin t, and define the analytic odd function

    q(s)=2∫_(S¹) (u·e₁) arcsin(s u·e₁) dσ(u),
    A(t)=cos t [q(s)/s] q'(s),  A(0)=1.                    (1)

Here σ is normalized uniform angular measure and the prime denotes derivative with respect to s. Then for every r<π/2,

    1 ≤ d_cal(C_r) ≤ min{ sec²(r/2), 1/min_(0≤t≤r) A(t) }
                  ≤ min{ sec²(r/2), 1/(1−sin⁴r) }.       (2)

In particular,

    d_cal(C_r) ≤ 1 + (3/64)r⁴ + O(r⁶)       as r→0.       (3)

The estimate is a global nonlinear retraction construction, not a local chart inverse tested only on the sheet.

## 1. Signed distance labels and exact extension

For horizontal u∈S¹ let

    l_u(x)=arcsin(⟨x,(u,0)⟩).

This is signed distance to the vertical great circle normal to u. On the cap it is smooth and |grad l_u|=1; equivalently the signed distance is 1-Lipschitz by integrating the gradient along cap geodesics. Its unit reverse-gradient trajectory is a great-circle arc pointing toward the equatorial point −(u,0). Since that endpoint lies outside C_r, the trajectory hits the cap boundary first at some b, and l_u(x)−l_u(b)=d(x,b). There is no singular endpoint of the trajectory before exit. Consequently the scalar envelope

    L_u(f)=inf_(b∈∂C_r) [f(b)+l_u(b)]

has L_u(J(x))=l_u(x). The inequality ≥ follows from 1-Lipschitzness; the reverse-gradient boundary point gives equality. Every L_u is 1-Lipschitz in the profile sup norm and varies continuously in u, uniformly for all bounded profiles, since l_u has that property uniformly on the compact cap. This works even on arbitrary bounded profiles, with inf rather than minimum.

Let

    Q(f)=2∫ u L_u(f)dσ(u) ∈R².

For any locally nonexpanding Riemannian two-dimensional probe F, the scalar Lipschitz coordinate L_u∘F has derivative a_u at almost every probe point for σ-almost all u (joint measurability and Fubini). Differentiating the integral gives d(QF)=2∫u a_uᵀ dσ, |a_u|≤1. The nuclear norm (sum of singular values) is ≤2∫|u||a_u|≤2, hence |det d(QF)|≤1. The composition is locally Lipschitz in the ordinary finite-dimensional sense. No Banach-space differentiability or curvature hypothesis on the probe is needed.

At x=(sin t e,cos t) rotational covariance and reflection about e show

    Q(J(x))=q(s)e,  s=sin t.

Here q'(s)=2∫(u·e₁)² /sqrt(1−s²(u·e₁)²)dσ>0, and q(0)=0, q'(0)=1. Hence T:x↦Q(J(x)) is a smooth radial chart onto the plane disk D_{q(sin r)}, with positive oriented Jacobian A(t) from (1): in polar coordinates the singular values are cos t q'(s) and q(s)/s. Let Π be nearest Euclidean disk projection and set

    P=T⁻¹ ∘ Π ∘ Q.

This fixes the full geometric sheet. Π is 1-Lipschitz; composition with T⁻¹ has absolute two-Jacobian at most 1/min A(t). At points mapped to its boundary, rank is ≤1 almost everywhere on that level set (constant level of a smooth defining function has zero derivative there); there is no hidden boundary derivative penalty. Alternatively extend the chart smoothly across the compact boundary and use ordinary chain rules almost everywhere for the Lipschitz composition. The estimate applies to every admissible probe, globally on the whole profile space. Combined with the preceding inverse chart estimate from Round XXXV it proves the first inequality of (2).

## 2. Exact series, elliptic integrals and quartic gain

Define c_j=binom(2j,j)/4^j. The angular moments are E[cos^(2j)θ]=c_j, a consequence of the constant Laurent coefficient in (z+z⁻¹)^(2j)/2^(2j). The arcsine Taylor coefficients are c_j/(2j+1), giving

    q(s)/s = Σ_(j≥0) [2c_j c_(j+1)/(2j+1)] s^(2j),
    q'(s) = Σ_(j≥0) 2c_j c_(j+1) s^(2j).                 (4)

These series converge uniformly on every compact subinterval of |s|<1 and are termwise nonnegative for s≥0. In particular q(s)=s+s³/8+3s⁵/64+O(s⁷). Multiplying by cos t=√(1−s²),

    A(t)=1−3 s⁴/64+O(s⁶)=1−3t⁴/64+O(t⁶).

The remainder estimate is uniform for t in a sufficiently small fixed interval, by analyticity. For t≤r it gives A(t)≥1−3r⁴/64−Cr⁶; evaluation at t=r gives the matching upper bound on the minimum. Taking reciprocals proves (3). The coefficient describes this **upper bound**, not the unknown infimum over all possible retractions.

For all 0≤y=s²<1, (4) gives

    A≥√(1−y)(1+y/8)(1+3y/8)≥√(1−y)(1+y/2).

The last expression is ≥1−y² because the squared difference is y²(5−y−4y²)/4≥0. This proves the final explicit bound in (2). Retaining j=2 terms gives the sharper computable lower bound
√(1−y)(1+y/8+3y²/64)(1+3y/8+15y²/64).
The exact integral can also be evaluated with complete elliptic integrals (modulus s):

    q(s)=4[E(s)−(1−s²)K(s)]/(πs),
    q'(s)=4[K(s)−E(s)]/(πs²),

where K=∫₀^{π/2}(1−s²sin²θ)^(-1/2)dθ and E uses exponent +1/2. For the second identity, reduce the derivative integral by reflection and rotation to ∫sin²θ/√(...), which is (K−E)/s². Integration by parts in q gives ∫cos²θ/√(...), equal to [E−(1−s²)K]/s². Values at zero are taken by their limits.

## 3. Why the old planar-flattening strategy cannot do this

Let L:C_r→R² be a smooth 1-Lipschitz embedded flattening, with everywhere positive absolute Jacobian (allow orientation reversal). Its Jordan boundary has length at most 2π sin r; the ordinary planar isoperimetric inequality gives area(L(C_r))≤π sin²r. If inf Jac L≥c, the area formula implies c·2π(1−cos r)≤π sin²r, or c≤cos²(r/2). Thus every chart-only construction with a global nonexpanding flattening and budget sup Jac L⁻¹ has budget at least sec²(r/2). The normalized chord chart of Round XXXV attains that lower bound within this strategy. The same scale-invariant result holds if a global Lipschitz constant K is used and the budget is K² sup Jac L⁻¹: rescale L by K⁻¹.

Our T is not a nonexpanding flattening: q(s)/s>1 for s>0. Instead the *ambient signed-distance observation moment* has determinant ≤1 on every probe, even though its separate singular values need not be ≤1. This is precisely why the new retraction improves the earlier quadratic obstruction. It is not a contradiction to the isoperimetric inequality.

## 4. Finite angular polygon calibration and deterministic convergence

Take evenly spaced u_i=(cos(2πi/m),sin(2πi/m)), m≥3. The second-moment identity (2/m)Σu_i u_iᵀ=I follows by summing roots of unity of order 2. The finite moment Q_m=(2/m)Σu_i L_{u_i}(f) retains the determinant bound by the same nuclear-norm argument.

Put v=sin t e and let g(a)=arcsin a for |a|≤sin r, continued linearly for |a|>sin r with slope sec r. This is a C¹ increasing function with 1≤g'≤sec r. Define

    q_m(v)=(2/m)Σ u_i g(u_i·v).

It is the gradient of a C² function Φ(v)=(2/m)Σ G(u_i·v), G'=g. Its Hessian is between I and sec r I by isotropy, so Φ(v)−y·v is coercive and strongly convex for every y. Thus q_m is a global C¹ diffeomorphism with inverse derivative norm ≤1. On the cap q_m(v)=Q_mJ(x) exactly. A globally defined finite-label retraction is

    P_m(f)= (w, √(1−|w|²)),   w=Π_{sin r}(q_m⁻¹(Q_m(f))).

On the interior unclipped region the inverse Jacobian multiplier is 1/[√(1−|v|²) det Dq_m(v)]; on the clipped set the composition has rank≤1 almost everywhere. This is a finite-dimensional nonlinear optimization (strictly convex two-variable minimization), not a claim that the angular sampling is exact outside the geometric sheet.

For error control let J_m= floor((m−1)/2). Since every entry of u uᵀ(u·v)^(2j) has Fourier degree at most 2j+2, equally spaced angular averaging is exact when 2j+2<m, i.e. for j<J_m. Each matrix term after multiplying by 2 is between zero and |v|^(2j)I (also for the discrete rule). Thus the difference of the two PSD terms has norm at most |v|^(2j), and c_j≤1 gives

    ||Dq_m(v)−Dq_∞(v)||op ≤ (sin r)^(2J_m)/(1−sin²r).

Both derivative matrices have operator norm ≤sec r. In dimension two the determinant is Lipschitz on this bounded set with constant 2 sec r: expand by replacing one column at a time and apply Hadamard. The above error therefore controls the minimum determinant budget uniformly over the entire cap. For m≥7, J_m≥3 and the finite construction retains the same quartic coefficient in (3) as r→0. No search over finitely many test probes is substituted for the all-probe estimate. Supporting rational Taylor and finite polygon tests are in verify.py; numerical optimization does not certify continuum optimality.

## 5. Boundaries of the conclusion

The cap is a simple positive-curvature disk. Its near-flat strict filling minimality is within Burago–Ivanov's [Annals 2010](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p10-p.pdf) theorem, whose proof uses an integrated form and not this global all-probe determinant map. Ivanov's [arXiv:0910.2257](https://arxiv.org/abs/0910.2257) concerns simple Finsler disks among disk fillings; the higher-topology and hemisphere implication is distinct. The discussion of the filling-area conjecture and recent partial estimates in Round XXXV remains applicable; [arXiv:2602.17859](https://arxiv.org/abs/2602.17859) also places the arbitrary-genus hemisphere problem in an open-problem context. No claim is made that the signed angular distance construction is unprecedented without a further independent literature audit.

The estimate is stronger than the old radial chart bound but does not show d_cal=1 even for arbitrarily small positive r. Nor does A(t)<1 near zero prove a lower bound on d_cal: it is merely the performance of this particular moment chart. Failure of an ordinary globally nonexpanding retraction is not an all-retraction determinant obstruction. Exact cap calibration remains a hard and sharply posed open problem in the architecture.

## 6. All-dimensional extension: quartic rather than quadratic

The same signed-distance construction works on C_r⊂S^n for every n≥2. Replace the horizontal circle by S^(n−1), set Q_n=n∫u L_u dσ, and put q_n(s)=n E[u₁ arcsin(su₁)]. The nuclear norm bound n implies |det d(Q_n F)|≤1 for every n-probe. The radial sphere-to-Euclidean sheet moment is T_n=q_n(s)e, whose absolute n-Jacobian is

    A_n(t)=√(1−s²) q_n'(s) [q_n(s)/s]^(n−1),  s=sin t.

Strict radial monotonicity and disk clipping are unchanged. Uniform angular moments E[u₁^(2k)]=(2k−1)!!/[n(n+2)⋯(n+2k−2)] follow, for example, by polar integration of an isotropic Gaussian. Hence

    q_n(s)/s = 1 + a_n s² + b_n s⁴ + O_n(s⁶),
    a_n=1/[2(n+2)],   b_n=9/[8(n+2)(n+4)].

The s² coefficient in A_n vanishes exactly since (n+2)a_n=1/2. For the s⁴ coefficient, before multiplying by √(1−s²) the value is

    (n+4)b_n + (n−1)(n+4)a_n²/2
      = (n²+12n+14)/[8(n+2)²].

Subtract 3/8 from the square-root multiplication, giving

    A_n(t)=1−(n²−1)t⁴/[4(n+2)²]+O_n(t⁶).

Consequently, in every dimension n≥2,

    1 ≤ d_cal(C_r) ≤ 1 + (n²−1)r⁴/[4(n+2)²] + O_n(r⁶).

The series has positive coefficients in both q_n(s)/s and q_n'(s); discarding terms beyond order y=s² gives the exact lower bound A_n≥√(1−y)(1+3a_n y)(1+a_n y)^(n−1)≥√(1−y)(1+y/2)≥1−y². Therefore d_cal(C_r)≤min{sec r,sec^n(r/2),1/(1−sin⁴r)} for all 0<r<π/2. This also improves the all-dimensional small-radius estimate of Round XXXV.

The old chart-only strategy has a dimension-dependent unavoidable quadratic excess: if L is a smooth nonexpanding embedded flattening into R^n, its embedded boundary has (n−1)-area≤|S^(n−1)|sin^(n−1)r. Euclidean isoperimetry then bounds its image volume by ω_n sin^n r. By change of variables, sup |Jac L⁻¹|≥n∫₀^r sin^(n−1)t dt/sin^n r=1+n r²/[2(n+2)]+O_n(r⁴). Rescaling again treats arbitrary global K. This bound is only for the chart strategy, whereas the signed moment escapes ordinary nonexpansion and achieves quartic scaling. No all-retraction lower bound greater than one follows.

## 7. Exact optimality among direction-weighted inverse-chart certificates

There is a useful minimax answer to the finite-polygon optimization problem at the level of this construction. Let σ' be any isotropic probability measure on S^(n−1) (including finite polygon or spherical-design measures). In horizontal coordinates let

    M_(σ')(v)=n∫ u uᵀ /√(1−(u·v)²) dσ'(u).

This derivative matrix is positive definite with eigenvalues between 1 and sec r on |v|≤sin r, by isotropy. The inverse-chart certificate for this angular moment is

    B(σ',r)=sup_(|v|≤sin r) [√(1−|v|²) det M_(σ')(v)]^(-1).

As before, continue arcsin linearly outside [−sin r,sin r] to obtain the global strongly convex gradient and clipping retraction. Uniform sphere measure minimizes B over all isotropic angular measures. Indeed fix a vector v with |v|=s. Haar average over R∈SO(n) of RᵀM_(σ')(Rv)R equals M_σ(v), where σ is uniform: for each fixed u the distribution of Rᵀu is uniform. Concavity of logdet gives

    log det M_σ(v) ≥ ∫ log det M_(σ')(Rv) dR.

Therefore on each sphere of radius s some direction has det M_(σ')(Rv)≤det M_σ(v). Take the worst inverse determinant and then maximize in s to prove B(σ',r)≥B(σ,r). Even continuous anisotropic weights cannot improve the certificate from (1) by this mechanism. This is **not** a lower bound on d_cal or even an assertion that the certificate equals the actual supremum of Jacobians of the composed retraction: the proof uses the universal numerator bound, which might not be saturated at an off-sheet profile. It is exact optimization only of the displayed, explicitly defined inverse-chart bound.

For illustration the independent grid + coordinate-refinement run in verification.txt samples the maximum in s and θ for each (r,m); below are selected sample values (rounded, not interval-certified maxima):

| r | m=4 | m=7 | m=64 |
|---:|---:|---:|---:|
| 0.1 | 1.00001254 | 1.00000470 | 1.00000470 |
| 0.3 | 1.00104405 | 1.00039149 | 1.00039149 |
| 0.6 | 1.01848196 | 1.00692281 | 1.00692276 |
| 1.4 | 3.02672861 | 1.79440174 | 1.69232500 |

These numbers illustrate the sharp small-radius gain and nonuniform discretization penalty near the hemisphere. The deterministic Fourier quadrature error from §4 and the concavity proof above, not the numerical maxima, establish the convergence and optimality statements.
