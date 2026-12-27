# UV mark admissibility, renormalization obstructions, and exact continuum planar models

The following separates inherited inequalities, support/OS admissibility, and actual nontrivial continuum models. It is not a construction of interacting 4D Yang-Mills.

## 1. Weighted extension and localization cost

Under core PPCC let X_i=sum_gamma c_i,gamma W_gamma, a finite or absolutely summable linear combination, with every contributing support inside D_i and B_i=sum |c_i,gamma| exp(c q(gamma)) finite. Then

    |K_m(X_1,...,X_m)|<=m! C^m prod B_i exp(-mu L(D_1,...,D_m)).   (1)

For each tuple the distances between actual supports are no smaller than those between envelopes. Minimize over spanning trees and apply multilinearity and the triangle inequality. Countable sums follow by dominated convergence of moments and their finite partition formulas. In particular compact geometric averaging with uniform weighted cost is admissible.

If actual supports are only within R_i,gamma of D_i, tree edge distances decrease by at most the sum of endpoint radii, hence the tree cost decreases by at most (m-1)sum R_i,gamma. Formula (1) holds with B_i replaced by

    B_i(m)=sum |c_i,gamma| exp(c q(gamma)+mu(m-1)R_i,gamma).

A single exponential localization norm does not control every m. Genuine all-order analyticity needs an order-sensitive summability estimate; it is not automatic from a quasi-local flow.

For a common random geometric substitution of word generators by actual holonomies and inverse generators by inverses, each sample induces a unital *-homomorphism pi. The functional E tr_N pi(P) is positive tracial since pointwise Tr pi(P)^*pi(P)>=0 and trace is cyclic. Independently interpolating each word value need not respect ww*=1. Algebraic positivity is not OS positivity; the latter is inherited only for observables belonging to the correct reflected support algebra.

## 2. A sharp Gaussian line renormalization obstruction

The regularized 4D Feynman covariance is delta_mu,nu G_a(x-y), with

    G_a(x)=integral_(a²)^infinity (4 pi t)^(-2) exp(-|x|²/(4t)) dt.

For a simple axis-aligned polygon with physical perimeter L let X_a be the Gaussian line circulation. Its variance is the double line integral of tangent dot products times G_a. For a segment of length ell the diagonal contribution is 2 integral_0^ell (ell-u) G_a(ue_1)du. The full line kernel integral is exactly 1/(4 pi^(3/2) a), by integrating the heat kernel in its first coordinate and then in t. Extending the segment integral to the full line incurs O_ell(log(1/a)): G_a(u)<=C min(a^-2,u^-2), so the omitted first moment on [0,ell] is logarithmic and the tail ell integral_ell^infinity G_a is bounded. Adjacent perpendicular edges contribute zero and nonadjacent disjoint edges have bounded cross terms. Hence

    V_a=Var X_a=L/(4 pi^(3/2) a)+O_gamma(log(1/a)).

For W_a=exp(i g_a X_a), exactly E W_a=exp(-g_a² V_a/2) ->0 when g_a² is comparable to 1/log(1/a). This exact Gaussian surrogate is not an interacting SU(N) theorem. For simple loops the corresponding formal lattice coefficient was computed in short-distance.md.

Multiplicative renormalization Z_a=exp(g_a² V_a/2) restores E(Z_a W_a)=1, but

    Var(Z_a Re W_a)=Z_a²(1+exp(-2g_a² V_a))/2 - 1 -> infinity.

This follows from cos² x=(1+cos 2x)/2 and the Gaussian characteristic function. Even fixed-color repeated-mark bounds therefore fail for this naive counterterm. Coincident insertions need separate renormalization. Creutz ratios of means are not bounded random trace marks (ratios of variables can have zeros in denominators); taking their logarithms also requires branch control. If all contributors' raw expectations vanish uniformly, bounded l¹ averages cannot amplify their means; translation averaging even preserves the mean exactly. None of these facts proves bare interacting Wilson loops always converge to zero; self-cancelling noncommutative line words are another distinction.

## 3. Physical flow locality and reflection positivity

[Lüscher–Weisz, arXiv:1101.0963](https://arxiv.org/abs/1101.0963) proves all-orders perturbative finiteness at positive gradient-flow time after ordinary renormalization. This does not give a nonperturbative PPCC all-order source bound or finite support. Positive flow time smooths over a physical scale sqrt(tau), not a hard radius.

For a dimensionless local link ODE suppose ||F_e(U)-F_e(V)||<=L_* sum_(f~e)||U_f-V_f|| with at most D_* neighbors. Wilson-staple vector fields satisfy this with constants independent of N under the normalized flow convention: telescope products of unitaries, and projection to traceless anti-Hermitian matrices has operator-norm bound at most two. If configurations agree within graph distance R, iterate the integral inequality along neighbor paths. Contributions shorter than R vanish and each remaining endpoint difference is at most 2. In the limit of the iteration the residual tends to zero by the factorial, giving

    ||U_e(t)-V_e(t)|| <=2 sum_(k>=R) (L_*D_*t)^k/k!.

For t=tau/a² and R proportional to r/a this estimate supplies no useful fixed-physical-radius locality because t/R tends to infinity. A uniform, genuinely diffusive estimate would be needed. The linear heat flow itself has nonzero infinite tails.

**Exact OS no-go.** Start with a massive stationary Gaussian field with temporal propagator 1/(omega²+m²). Under positive physical-time heat smoothing its covariance is

    C_tau(t)=integral e^(-2tau omega²) exp(i omega t)/(omega²+m²) d omega/(2 pi).

It satisfies C_tau'(0)=0 and C_tau''(0)<0 by differentiation under the integrable Gaussian weight. Reflection positivity for a field incorrectly treated as point-local at its center would require the two-by-two matrix with diagonal C_tau(2s), C_tau(2t) and off-diagonal C_tau(s+t) to be positive semidefinite for s,t>0. Taylor expansion, at distinct s,t decreasing in fixed ratio, gives determinant

    C_tau(0) C_tau''(0) (s-t)² + o((s-t)²)<0.

Consequently even a massive reflection-positive underlying Gaussian theory can lose positivity if full Euclidean heat smearing is declared to be a local time observable. A genuine time slice or genuinely supported slab works differently; see typed-extension.md. This refutes the proposed automatic finite slab + OS assertion, not lattice gauge reflection positivity.

## 4. Actual 2D continuum planar Yang-Mills calibration

Let SU(N) carry its bi-invariant metric <X,Y>=-N Tr(XY), heat semigroup generator Delta/2. On finite planar polygonal graphs with free outer boundary assign face f heat kernel time t_f=lambda area(f). Subdivision of a face is exactly consistent because integrating the splitting holonomy gives K_t1*K_t2=K_(t1+t2); edge subdivision is Haar invariance. Choosing planar tree and eliminating dual-tree leaves successively replaces remaining edges by independent face holonomies of the specified heat laws. Hence every fixed based loop becomes a word in finitely many independent variables, and subdivision gives the continuum cylindrical law.

For any finite word degree L, products of normalized trace words with at most L total letters span a finite formal space stable under each independent heat generator. Indeed for an orthonormal basis X_a of su(N),

    sum X_a²=-(1-N^-2)I,
    sum X_a A X_a=-tr_N(A) I+N^-2 A,
    sum tr_N(A X_a) tr_N(B X_a)=-N^-2 tr_N(AB)+N^-2 tr_N(A)tr_N(B).

These follow by projecting the matrix-unit completeness relation to the traceless skew-Hermitian subspace. Derivatives insert X_a, inverses give a minus sign, and paired insertions split or join traces through these identities without increasing total word length. Thus expectation solves a finite linear ODE in each t_f with coefficients polynomial in N^-2, initial values all one. Finite matrix exponentials give convergence for every fixed product uniformly on compact time sets. Cross-trace derivative terms have factor N^-2, so the limiting generator acts by Leibniz on trace products; its semigroup and evaluation at identity are multiplicative (differentiate the product of the solutions, use finite-dimensional uniqueness). This proves leading factorization. The same analytic matrix dependence gives O(N^-2) variance for each fixed word. Cutoff independence follows from exact subdivision consistency; positivity passes to pointwise limits. This derives the familiar 2D planar master field on these graph recipes. For established master-field theory and higher genus extensions see [Dahlqvist–Lemoine, arXiv:2201.05886](https://arxiv.org/abs/2201.05886).

For one simple loop with area time t, the heat generator identities give

    E tr U_t = exp(-(1-N^-2)t/2),
    E |tr U_t|² = N^-2+(1-N^-2) exp(-t).

The second equation follows either from F tensor F* decomposition or by differentiating the product with the last identity; its differential equation is y'=N^-2-y. Initial values are 1. Therefore

    lim E tr U_t = exp(-t/2),
    lim N² Var(tr U_t) = 1-(1+t)exp(-t)>0      (t>0).

The limiting unitary is nonscalar, since its centered tracial squared norm is 1-exp(-t)>0, and the mean is nonzero for positive finite t. This is a genuine UV-independent nontrivial continuum gauge and planar fluctuation calibration in dimension two. It is not a theorem about all mixed cumulants in arbitrary 2D periodic Wilson Gibbs models; source-zeros.md proves that stronger statement false. It does not settle the 4D interacting case.

## 5. Smooth four-dimensional Gaussian matrix surrogate

Fix tau>0. Let Hermitian Gaussian matrix fields A_mu have covariance N^-1 delta_mu,nu delta_il delta_jk G_(sqrt(a²+2tau))(x-y). For a piecewise smooth path take actual unitaries U_gamma=Pexp(i g integral A_mu dx^mu). At fixed positive tau, fixed finite polygon recipes have a simultaneous a→0,N→infinity planar trace limit (not a local-gauge-invariant interacting Yang-Mills law).

Proof. Approximate path-ordered exponentials by finite products of matrix exponentials. Wick pairing on each finite family of matrices gives a uniform bound (M-1)!! C^(M/2) for the absolute sum of pairings of total even degree M in normalized trace products: the free index-loop count cannot exceed M/2 plus the number of normalized boundary traces. Terms with crossings in a trace or connected between normalized traces have strictly fewer free index loops than the maximal count; equivalently the orientable ribbon surface Euler count gives a factor N^-2 for each lost handle or a connection between two boundary traces. Thus finite monomials have a planar, factorizing limit. The sum of multiexponential coefficients at total degree M is (sum |alpha_j|)^M/M!, and (M-1)!!/M!=1/(2^(M/2)(M/2)!), yielding absolute convergence uniform in a,N, allowing passage to the limit at fixed mesh.

For generators H(s),H_mesh(s) along each smooth path segment, unitarity and Duhamel give ||U_H-U_Hmesh||_(2,tr)<=integral ||H(s)-H_mesh(s)||_(2,tr)ds. Positive tau gives uniformly bounded covariance and derivatives, so the mean squared matrix increment in normalized Hilbert-Schmidt norm tends uniformly to zero as the mesh shrinks. Telescoping products and trace Cauchy-Schwarz transfer this to all finite normalized trace products. This proves a limit independent of the correlated cutoff/color sequence. Positivity and traciality pass to the limit.

At small fixed nonzero g the Dyson expansion gives tau(U_gamma)=1-g² V_tau/2+O(g^4), where V_tau is the regularized line variance from Section 2; the same Gaussian pairing majorant controls the tail. For a nonzero closed line current its Fourier expression is the integral of e^(-2tau |p|²)|Jhat(p)|²/|p|², up to Fourier normalization, strictly positive by injectivity of Fourier transform. Thus 0<|tau(U_gamma)|<1 at sufficiently small g: the state is nontrivial and is not the free-group delta trace. This is a controlled *Gaussian matrix surrogate* over actual 4D geometry, not an interacting gauge proof or a construction of local flowed OS fields; no gap is inferred.

## 6. Firewall and exact remaining issue

The [October 2026 continuum construction](https://github.com/yang-mills-group/OpenAI-YM-20261028) and [November 10 assessment](https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf) concern continuum reconstruction from renormalized lattice curvature insertions, not the simultaneous large-color/UV bound or bounded Wilson-loop master field. The [2026 heat-kernel large-N work](https://arxiv.org/abs/2606.28945) treats strong-coupling lattice expansions; detailed comparison in anti-collapse.md. No recent unverified result is used as a proof input.

The finite-slab extension and weighted-support inequalities are exact. Neither a uniform perturbative flow series, an actual 4D nontrivial joint state, uniform flowed fluctuation covariance nor a full interacting PPCC bound has been proved. A UV-finite mark must be connected to the genuine physical trajectory with appropriate support, norm and nondegeneracy. This is the decisive open gate, not a renormalization convention.
