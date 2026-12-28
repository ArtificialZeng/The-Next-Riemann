# Local-Maxwellian shear: exact transport Fisher tensor and interacting collision ignition

Use normalized spatial Haar on $\mathbb T^d$, $d\ge2$; $M(v)=(2\pi)^{-d/2}e^{-|v|^2/2}$. For a smooth periodic nonconstant $U$, let $f_0=M(v-U(x_2)e_1)$, $A=\int (U')^2>0,\ B=\int U^2$. For $U=a\sin(mx_2)$ on the $2\pi$-torus these are $A=a^2m^2/2,\ B=a^2/2$. Use ordinary Landau
$$
 a(z)=|z|^{\gamma+2}\Pi_z,\qquad Q(g,f)=\nabla_v\cdot\int a(v-w)(g(w)\nabla_v f(v)-f(v)\nabla_wg(w))dw .
$$
Numerical coefficients are for this normalization; the physical dimension is three.

## 1. Whole free transport Fisher tensor

The exact solution of the collisionless *free transport* equation is
$$
 f(t,x,v)=M(v-U(x_2-tv_2)e_1).
$$
Write $y=x_2-tv_2,\ w=v-U(y)e_1$. Direct scores are $\nabla_x\log f=U'(y)w_1e_2,\ \nabla_v\log f=-w-tU'(y)w_1e_2$. Changing $x_2$ to $y$ at fixed $v$, then $v_1$ to $w_1$, gives the product measure Haar × standard Gaussian. Gaussian first and second moments and $\int U'=0$ therefore give the exact Fisher blocks (subscript $E_{22}=e_2e_2^\top$):
$$
 I_{xx}=AE_{22},\quad I_{xv}=-tAE_{22},\quad I_{vv}=I_d+t^2AE_{22}.
$$
For scores relative to $M$, add $v$ to velocity score, obtaining $V=Ue_1-tU'w_1e_2$; the first two blocks identical and $I_{vv}^{\rm rel}=BE_{11}+t^2AE_{22}$. The active absolute Fisher block has determinant $A$ at all times. Thus absolute $I_v=d+A t^2$ grows exactly as $(mt)^2$; signed cross term remembers transport direction. Free entropy is conserved by measure preservation. The spatially averaged one-particle velocity marginal stays the same for all $m$ and $t$, by the spatial change of variable.

## 2. Actual Landau entropy-production ignition

Let $f$ solve $\partial_t f+v\cdot\nabla_x f=Q(f,f)$ on its genuine local smooth interval, from $f_0$. Its Landau entropy production is
$$
 D(f)=\tfrac12\int dx\,dv\,dw\, ff_* |z|^{\gamma+2}
              |\Pi_z(\nabla_v\log f-\nabla_w\log f_*)|^2 .
$$
**Theorem.** With local $C_t^1C_v^1$ regularity at zero and positivity there,
$$
 \liminf_{t\downarrow0}D(f(t))/t^2\ge
 A\kappa_{d,\gamma},\qquad \kappa_{d,\gamma}=\frac{E_{Z\sim N(0,2I_d)}|Z|^{\gamma+4}}{d+2}.
$$
Assume $\gamma+4>-d$. Under uniform integrability of the divided production integrands, equality holds, i.e. $D(f(t))=A\kappa t^2+o(t^2)$. In three-dimensional Coulomb case $\kappa=4/(5\sqrt\pi)$; Maxwell $\kappa=4d$.

Each initial density is a local Maxwellian so $Q(f_0,f_0)=0$. The *actual* PDE then gives $\partial_t\log f|_0=-U'w_1 w_2$; its velocity derivative is $-U'(w_2e_1+w_1e_2)$. With $S=E_{12}+E_{21}$, the initial pair score difference is $-z$, killed by $\Pi_z$, so
$$
 t^{-1}\Pi_z(\nabla\log f(t)-\nabla\log f_*(t))\to-U'\Pi_z S z .
$$
Fatou applies to the nonnegative integrands. The pair distribution of $z$ at time zero is $N(0,2I_d)$ at each $x$. For its independent uniform unit direction $\theta$, the spherical expectation $E|\Pi_\theta S\theta|^2=2/d-4/(d(d+2))=2/(d+2)$. This yields the coefficient. In Coulomb $E|Z|=4\pi(4\pi)^{-3/2}\int_0^\infty r^3e^{-r^2/4}dr=4/\sqrt\pi$; Maxwell $E|Z|^4=4d(d+2)$. A sufficient equality condition is $ff_*\le C e^{-c(|v|^2+|w|^2)}$ and a uniform polynomial bound on $\partial_t\nabla_v\log f$; this gives domination also at locally integrable $|z|^{-1}$ for Coulomb. Do not derive this logarithmic bound from Gaussian upper alone.

Actual local Coulomb solution: [Henderson–Snelson–Tarfulea 1712.07111 Thm.1.1](https://arxiv.org/pdf/1712.07111) yields existence and uniqueness in Gaussian-weighted uniformly local Sobolev spaces for the smooth periodic shear (any high finite Sobolev order, with slightly weakened Gaussian exponent). Extend periodically and use uniqueness to preserve periodicity. High order Sobolev embedding gives continuity of the required derivatives. The PDE RHS evaluated in local $C_v^1$ is continuous at zero by the integrable Coulomb convolution with Gaussian-decaying derivatives, moving derivatives onto density, and the local delta term. Compact positivity follows by local continuity from the strictly positive datum. This justifies the pointwise limit and rigorous liminf without assuming score bounds or global continuation. If the integrated entropy inequality holds, entropy drop has liminf after division by $t^3$ at least $A\kappa/3$; equality of coefficient uses entropy balance and UI. Free transport formula does **not** hold as an interacting solution.

## 3. Exact transport–collision commutators

In 3D the nondivergence form is $Q(f,f)=(a*f):D_v^2 f-(c*f)f$, where $c=\partial_i\partial_j a_{ij}$, $c=-2(\gamma+3)|z|^\gamma$ for $\gamma>-3$, and $c=-8\pi\delta_0$ at Coulomb. Let $T=v\cdot\nabla_x$, $DQ_f[h]=Q(h,f)+Q(f,h)$. Differentiating the two velocity slots and using $D_{v_i v_j}Tf=TD_{v_i v_j}f+\partial_{x_i v_j}f+\partial_{x_j v_i}f$ gives
$$
 TQ(f,f)-DQ_f[Tf]=
 \left(\int a(z)(z\cdot\nabla_x f_*)dw\right):D_v^2 f
 -f\int c(z)(z\cdot\nabla_x f_*)dw
 -2(a*f)_{ij}\partial_{x_i v_j}f .
$$
The middle term vanishes distributionally in Coulomb since $z\delta_0=0$. This is the nonlinear vector-field commutator, not a commuting linear scalar collision frequency. At the local Maxwellian $TQ=0$ but the derivative in the direction $Tf$ is generally nonzero, measured by the shear stress below.

For positive smooth decaying solution use $h=\log(f/M), X=\nabla_x h,V=\nabla_v h,C=Q(f,f)/f$. The exact material score equations are
$$
 (\partial_t+T)X=\nabla_x C,\quad(\partial_t+T)V=-X+\nabla_v C .
$$
For either coordinate derivative $a$,
$\partial_a C=(Q(\partial_a f,f)+Q(f,\partial_a f))/f-C\partial_a\log f$. Velocity translation covariance justifies commuting the derivative into **both** slots. Integrating derivatives of $\int fX X^\top,\int f X V^\top,\int f VV^\top$ gives respectively transport terms $0,-I_{xx},-I_{xv}-I_{xv}^\top$, plus collision terms
$$
 R_{PW}=\int Q P W^\top+\int f((\nabla_{a} C)W^\top+P(\nabla_b C)^\top)
$$
for $P,W$ the $a,b$ scores. Initial collision terms zero since $C=0$ identically. Under enough time differentiability and tail integrability to differentiate twice, the relative tensor satisfies
$$
 I_{vv}''(0)=2AE_{22},\qquad I_{xv}''(0)=A\kappa_{d,\gamma}E_{22}.
$$
Proof: linearize around translated Maxwellian. The linearization $\mathcal L_M(Mh)$ has symmetric weak form with $\int\psi\,\mathcal L_M(Mh)=-\frac12\iint MM_* (\nabla\psi-\nabla\psi_*)^\top a(\nabla h-\nabla h_*)$. With both tests $w_1w_2$, this is exactly $-\kappa$ by the same angular moment. Thus $Q_t(0)=-U'\mathcal L_M(Mw_1w_2)$ and $\int w_1w_2 Q_t=U'\kappa$; other first-row stress moments vanish by reflection. At zero $V=Ue_1$ is constant in velocity, so collision contributions to $I_{vv}''$ vanish by mass and momentum conservation, $\int f_0\nabla_v C_t=\int\nabla_vQ_t+\int wQ_t=0$. The transport term then gives $2AE_{22}$. In $I_{xv}''$, terms with $Q_tXV^\top$ and $(\nabla_xC_t)V^\top$ integrate to zero in velocity by mass and momentum conservation (including differentiation in $x$). The term $f_0 X(\nabla_v C_t)^\top$ integrates to $U'e_2(\int w_1 w Q_t)^\top$, giving $A\kappa E_{22}$. Unlike free transport, the cross block has a nonzero collision-induced second derivative. The twice-differentiated identities are stated with explicit integration hypotheses, not as an automatic global Lyapunov inequality for every local solution.

## 4. Exact linear kinetic hypocoercivity

For kinetic Ornstein–Uhlenbeck $\partial_t f+Tf=\Delta_v f+\nabla_v\cdot(vf)$, $L=\Delta_v-v\cdot\nabla_v-T$, relative $h=\log(f/M)$,
$$
 \partial_t h=Lh+|V|^2,\quad
 \partial_t X=LX+2V\cdot\nabla_v X,\quad
 \partial_t V=LV-V-X+2V\cdot\nabla_v V.
$$
Weighted integration by parts against $f=Me^h$ cancels the score drift terms: for scores $P,W$ with added sources $F_P,F_W$, derivative of $\int fPW$ is $-2\int f\nabla_vP\cdot\nabla_vW+\int f(F_PW+PF_W)$. Taking traces/cross contractions gives
$$
 H'_{\rm rel}=-I_{vv},\quad I_{xx}'=-2\int f|\nabla_vX|^2,\quad
 I_{xv}'=-I_{xx}-I_{xv}-2\int f\nabla_vX:\nabla_vV,\quad
 I_{vv}'=-2I_{vv}-2I_{xv}-2\int f|\nabla_vV|^2 .
$$
For $\mathcal E=H_{\rm rel}+I_{xx}+\frac12I_{xv}+\frac14I_{vv}$,
$$
 \mathcal E'=-\int f(\tfrac12|X|^2+X\cdot V+\tfrac32|V|^2)
 -2\int f(|\nabla_vX|^2+\tfrac12\nabla_vX:\nabla_vV+\tfrac14|\nabla_vV|^2)
 \le-\tfrac14(I_{xx}+I_{vv}).
$$
The second quadratic matrix has determinant $3/16$; subtracting $I/4$ from the first leaves positive diagonals and determinant $1/16$. Valid for positive smooth decaying solutions with integration justified, or by smooth approximation in a corresponding finite Fisher class. Credit [Villani, Hypocoercivity, §7 and Thm 38](https://arxiv.org/pdf/math/0609050). This exact calibration does not supply the nonlinear Coulomb coercive bound. The verifier tests only the finite score identities and coefficients, not analysis of PDE solutions.
