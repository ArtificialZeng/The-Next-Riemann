# Exact collision tensor, logarithmic grazing wall and anisotropic Fisher obstructions

Use the three-dimensional ordinary Landau kernel $a(z)=|z|^{\gamma+2}P_z,\ P_z=I-zz^\top/|z|^2$, $-3\le\gamma\le0$. All integrals are at a fixed spatial point, with suitable integrability, or are evaluated on explicit smooth probability densities. No assertion of global spatially inhomogeneous regularity.

## 1. Exact spherical pair-collision tensors

Let $z=v-w,\ r=|z|$, scattering angle $\vartheta$, $s=(1-\cos\vartheta)/2$. Choose $e$ uniform on the circle in $z^\perp$. An equal-mass elastic collision changes $v$ by
$$
 \Delta=-s z+r\sqrt{s(1-s)}\,e,\qquad w'=w-\Delta.
$$
This is obtained by replacing $z$ by $z\cos\vartheta+r e\sin\vartheta$ at fixed center. In particular momentum and quadratic energy are preserved, $|\Delta|^2=sr^2$. Circle symmetry gives $Ee_i e_j=P_{ij}/2$ and fourth moment $(P_{ij}P_{kl}+P_{ik}P_{jl}+P_{il}P_{jk})/8$: rotate to $e=(0,\cos\phi,\sin\phi)$ and integrate elementary trigonometric monomials. Odd tensors vanish. Consequently
$$
\begin{aligned}
 E\Delta&=-sz,\\
 E\Delta^{\otimes2}&=s^2zz^\top+\tfrac12s(1-s)r^2P,\\
 E\Delta^{\otimes3}&=-s^3z^{\otimes3}-\tfrac12s^2(1-s)r^2\mathrm{Sym}(zP),\\
 E\Delta^{\otimes4}&=s^4z^{\otimes4}+\tfrac12s^3(1-s)r^2\mathrm{Sym}(zzP)
                     +\tfrac18s^2(1-s)^2r^4\mathrm{Sym}(PP).
\end{aligned}
$$
Here Sym sums respectively 3, 6 and 3 distinct tensor placements (not averages). These identities are geometric, independent of the radial power kernel.

Let finite angular measure $b(ds)$ include its angular Jacobian, $M_j=\int s^j b(ds)$, $M_1>0$. For smooth test $\phi$ with bounded derivatives through fourth, expand
$\Psi=\phi(v+\Delta)+\phi(w-\Delta)-\phi(v)-\phi(w)$
to third order with integral fourth remainder. The tensors give
$$
 \int E\Psi\,b(ds)
 =M_1[-z\cdot(\nabla\phi(v)-\nabla\phi(w))
 +\tfrac14r^2P:(D^2\phi(v)+D^2\phi(w))]+\mathrm{Err},
$$
$$
 |\mathrm{Err}|\le C M_2(r^2\|D^2\phi\|_\infty+r^3\|D^3\phi\|_\infty+r^4\|D^4\phi\|_\infty).
$$
Indeed the second tensor differs from $sr^2P/2$ by $O(s^2r^2)$; third tensor is $O(s^2r^3)$; $|\Delta|^4=s^2r^4$. Normalizing collision intensity by $4/M_1$ and multiplying by $r^\gamma$ gives exactly the usual weak Landau kernel
$$
 W_\phi=a:(D^2\phi(v)+D^2\phi(w))+2b_L\cdot(\nabla\phi(v)-\nabla\phi(w)),\quad b_L=-2r^\gamma z,
\quad \int \phi Q=\tfrac12\iint ff_*W_\phi .
$$
The integrated error is bounded by the corresponding pair moments with powers $\gamma+2,\gamma+3,\gamma+4$, plus $C M_2/M_1$. In particular at Coulomb the first power is $-1$; do not replace this negative moment by a positive velocity moment. For angular concentration in $s\le h$, $M_2/M_1\le h$, with $h$ the squared-angle parameter, not the scattering angle itself.

**Sharp Rutherford logarithm.** Take $b(ds)=s^{-2}\mathbf1_{\epsilon\le s\le T_0}ds$, $0<T_0\le1$ fixed, so $M_1=\log(T_0/\epsilon)$, $M_2=T_0-\epsilon$. For $z=e_1,\ v=e_1/2,w=-e_1/2,\ \phi(x)=x_2^4$ with a smooth cutoff equal one on the unit ball, leading Landau term is zero and exact pair change is $E\Psi=3s^2(1-s)^2/4$. Thus unscaled angular remainder equals
$$
 \frac34[T_0-T_0^2+T_0^3/3-(\epsilon-\epsilon^2+\epsilon^3/3)] .
$$
After dividing by $M_1$, its asymptotic positive constant times $1/\log(T_0/\epsilon)$ proves sharpness; the physical $4/M_1$ normalization just multiplies by four. This is a statement of weak collision-generator accuracy, not PDE grazing convergence nor a Fisher monotonicity theorem for Rutherford kernels.

## 2. Exact anisotropic Gaussian entropy-dissipation atlas

For probability $f=N(0,\Sigma)$ with positive definite covariance, $Z=v-w\sim N(0,2\Sigma)$. The entropy production in this kernel normalization is
$$
 D_\gamma(f)=\tfrac12 E[|Z|^\gamma|Z\times\Sigma^{-1}Z|^2].
$$
Diagonalize $\Sigma$ by orthogonal change of variables, with eigenvalues $\lambda_i>0$. Put $T=\sum\lambda_i,\ I=\sum1/\lambda_i,\ d_{ij}=(\lambda_i-\lambda_j)^2/(\lambda_i\lambda_j)$. Independence and Gaussian moments yield the exact Maxwell law
$$
 D_0=2\sum_{i<j}d_{ij}=2(TI-9).
$$
For $s=-\gamma>0$, use $|Z|^{-s}=\Gamma(s/2)^{-1}\int_0^\infty t^{s/2-1}e^{-t|Z|^2}dt$. All terms nonnegative; each Gaussian factor has Laplace moment $E Z_i^2e^{-tZ_i^2}=2\lambda_i(1+4t\lambda_i)^{-3/2}$. Hence
$$
 D_{-s}=\frac2{\Gamma(s/2)}\sum_{i<j} d_{ij}
  \int_0^\infty
  \frac{t^{s/2-1}\prod_k(1+4t\lambda_k)^{-1/2}}
       {(1+4t\lambda_i)(1+4t\lambda_j)}dt .
$$
Convergent through $s=3$, including strict positivity except scalar covariance. Write $Z_i=\sqrt{2\lambda_i}R\,U_i$, $R,U$ independent radius/direction of standard Gaussian. Cross-product square homogeneous degree four; $2\lambda_{\min}R^2\le|Z|^2\le 2\lambda_{\max}R^2$. Factoring the radial moment ratio yields
$$
 C_s\lambda_{\max}^{-s/2}D_0\le D_{-s}\le C_s\lambda_{\min}^{-s/2}D_0,\qquad
 C_s=2^{-s}\Gamma((7-s)/2)/\Gamma(7/2).
$$
Constants are sharp by taking unequal $\lambda_i$ approaching a common value, squeezing the ratio by these two bounds. This is exact at the **Gaussian datum**, not a claim that anisotropic Gaussians flow within the Gaussian manifold.

For arbitrary centered homogeneous probability with enough moments, weak Maxwell collision against $v_i v_j$ gives
$\dot\Sigma=4T I_3-12\Sigma$ with $T=\operatorname{tr}\Sigma$ constant: the pair weak integrand including factor $1/2$ is $2|z|^2\delta_{ij}-6z_i z_j$. Thus this is a closed covariance ODE even without Gaussianity. At Gaussian initial data the directional derivative of absolute Fisher $I(f)=\int|\nabla f|^2/f$ along $Q$ is $-\operatorname{tr}(\Sigma^{-2}\dot\Sigma)$, from first variation $-2\Delta\log f-|\nabla\log f|^2$ and mass conservation. It equals
$$
 12I-4T\sum_i\lambda_i^{-2}\le0
$$
by $\sum\lambda_i^{-2}\ge I^2/3$, $TI\ge9$. The identity is valid as an initial jet/directional derivative under justified differentiation, not the general Fisher theorem of Guillen–Silvestre.

## 3. Sharp obstruction to stronger-than-kernel Fisher weight

For every $-3\le\gamma<0,\ \beta>\gamma$, there are smooth positive centered mixtures with entropy converging to the standard Maxwellian entropy, uniformly bounded mass, energy and any **prespecified finite polynomial moments**, but
$$
 D_\gamma(f_R)\to0,\qquad \int f_R\langle v\rangle^\beta|\nabla\log f_R|^2\to\infty.
$$
Choose $u$ with $\max(0,-\beta)<u<-\gamma$, $M_0>\max(2,u,\text{highest prescribed moment})$, $p=R^{-M_0},\delta=R^{-(M_0+u)/2}$. Let $f_R=(1-2p)G_0+pG_++pG_-$, $G_0=N(0,I)$, $G_\pm=N(\pm Re_1,\operatorname{diag}(\delta^2,1,1))$. All moments prescribed bounded; entropy lies between weighted component entropies and that sum plus the mixing weights' entropy by convexity/log-sum, with both errors tending to zero since $p|\log\delta|\to0$. On $v_1=R+t\delta,\ 1\le t\le2,\ |v_\perp|\le1$, the positive spike exponentially dominates background and opposite spike. Every component's axial derivative has negative sign, and $|\partial_1G_+|\ge G_+/\delta$. The Fisher integral on that slab is at least a fixed multiple of $R^\beta p\delta^{-2}=R^{u+\beta}$. A relative Maxwellian score gives same divergence (the additional $O(R)$ term is negligible compared to $\delta^{-1}$).

For upper dissipation, the score of a mixture is the posterior average of component scores; Jensen for squared projected differences bounds $D_\gamma$ by the weighted sum of cross-component pair dissipations. For components with means $m e_1,n e_1$ and axial standard deviations $d_i,d_j\in\{1,\delta\}$, write $z=(m-n)e_1+U-V$ for centered component Gaussian variables. Difference of scores equals $-z+Ce_1$ with $C=m-n+(1-d_i^{-2})U_1-(1-d_j^{-2})V_1$. Pair integrand equals $|z|^\gamma |z_\perp|^2 C^2$. Perpendicular differences independent of $C,z_1$ and $N(0,2I_2)$. Same narrow mean pair costs at most $O(\delta^{-2})$ using $|z|^\gamma|z_\perp|^2\le |z_\perp|^{\gamma+2}$, locally integrable for $\gamma\ge-3$. Background self zero. Different means separated by $R$ or $2R$: on $|z_1|\ge |m-n|/2$, bound by $C_\gamma R^\gamma(R^2+\delta^{-2})$. Complement is exponentially rare by the Gaussian axial variance $\le2$; Cauchy–Schwarz in $C$ and the same independent perpendicular bound make its contribution exponentially small times $O(R^2+\delta^{-2})$. Summing weights,
$$
 D_\gamma\lesssim pR^\gamma(R^2+\delta^{-2})+p^2\delta^{-2}
 =O(R^{\gamma+u}+R^{\gamma+2-M_0}+R^{u-M_0})\to0.
$$
Energy may be normalized exactly by a dilation tending to one, which changes $D_\gamma$ by the dilation's factor to power $\gamma$ and weighted Fisher comparably. Thus no bound of this stronger weight follows merely from these quantities. This does not contradict known weighted Coulomb Fisher coercivity with the kernel weight $\gamma$.

## 4. Near-diagonal Coulomb weak-response blowup despite bounded entropy

A different concentration example addresses the negative pair moment in §1. Take $f_\epsilon=(1-p)G_0+p\,N(0,\epsilon^2\operatorname{diag}(a_0^2,1,1))$, $p=1/|\log\epsilon|$, fixed small $a_0>0$, $\epsilon\to0$. All positive moments (separately for each order) uniformly bounded. Entropy bounded by weighted component entropy since the spike contribution $3p\log(1/\epsilon)+O(p)$ stays bounded. Coulomb weak quadratic test $v_1^2$ gives $2 E[|Z|^{-1}(1-3Z_1^2/|Z|^2)]$. The spike self-pair contributes $2p^2\epsilon^{-1}c(a_0)$, where
$$
 c(a)=E[|\operatorname{diag}(a,1,1)G|^{-1}(1-3a^2G_1^2/|\operatorname{diag}(a,1,1)G|^2)],\quad G\sim N(0,2I).
$$
As $a\downarrow0$, dominated by $2/(G_2^2+G_3^2)^{1/2}$, integrable, hence $c(a)\to E[(G_2^2+G_3^2)^{-1/2}]>0$. Choose fixed such $a_0$. Mixed pair covariance $\ge I$, so their absolute contributions uniformly bounded by integrability of $|Z|^{-1}$; background isotropy gives zero. Thus the weak instantaneous derivative diverges to $+\infty$ like $p^2/\epsilon$ despite bounded entropy and moments. Exact energy restoration by dilation tends to identity. This is a time-zero collision functional, not a finite-time blow-up theorem. Near-diagonal control in logarithmic grazing limits really matters.

The verifier uses only standard-library rational tensor expansions, Gaussian contractions, and exponent inequalities for the constructed families. It does not perform or certify analytic integration of a singular evolution.
