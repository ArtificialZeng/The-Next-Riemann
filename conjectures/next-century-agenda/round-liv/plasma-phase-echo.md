# Exact phase-mixing norms, collisional echo crossover and relativistic moment jets

Every model below is typed. A passive linear propagator is not a nonlinear self-consistent plasma; a prescribed kick is not a Poisson-generated force. The collective-field identities are genuine local classical PDE identities or exact explicit linear solutions. Work in one Fourier direction of $\mathbb T^3_x\times\mathbb R^3_v$ with unit Maxwellians in unused velocity components when lifting the linear scalar formulas.

## 1. Exact passive transport-diffusion and Ornstein–Uhlenbeck norms

For spatial mode $k\ne0$ use velocity Fourier transform $\widehat h(\eta)=\int e^{-i\eta v}h(v)dv$. Passive pure diffusion $\partial_t h+v\partial_x h=\nu\partial_v^2h$ gives by characteristics
$$
 \widehat h_k(t,\eta)=\widehat h_{k,0}(\eta+kt)
              \exp[-\nu\int_0^t(\eta+kr)^2dr] .
$$
Density $\eta=0$ therefore has attenuation $\exp(-\nu k^2t^3/3)$, with no approximation. This pure velocity diffusion does not conserve a Maxwellian.

For Ornstein–Uhlenbeck Fokker–Planck collision $\nu\partial_v(\partial_v+v)h$ instead, take $\mu=(2\pi)^{-1/2}e^{-v^2/2}$. Put
$$
 a_\nu(t)=(1-e^{-\nu t})/\nu,\quad b_\nu(t)=\int_0^t a_\nu(r)dr=(\nu t-1+e^{-\nu t})/\nu^2,
$$
$$
 D_{\nu,k}(t)=\nu k^2\int_0^t a_\nu(r)^2dr
 =\frac{k^2}{\nu^2}(\nu t-\tfrac32+2e^{-\nu t}-\tfrac12e^{-2\nu t}).
$$
Fourier characteristic of $\partial_t\widehat h+(\nu\eta-k)\partial_\eta\widehat h=-\nu\eta^2\widehat h$ gives
$$
 \widehat h(t,\eta)=\widehat h_0(e^{-\nu t}\eta+ka_\nu(t))
  \exp[-\nu\int_0^t(e^{-\nu r}\eta+k a_\nu(r))^2dr].
$$
Thus density-functional norm on initial $L^2(\mu^{-1}dv)$ is exactly $e^{-D_{\nu,k}}$ by Cauchy–Schwarz, attained by $h_0=\mu e^{ik a_\nu(t)v}$. When $\nu t\le1$, $r/2\le a_\nu(r)\le r$, hence $\nu k^2 t^3/12\le D\le\nu k^2t^3/3$. At $t=c(\nu k^2)^{-1/3}$ with fixed $k$ and $\nu\to0$, $D\to c^3/3$. Long-time exponent instead asymptotic $k^2t/\nu$.

**Sharp full operator norm (distinct factor).** On $h=\mu g$ the generator is $\nu(\partial_v^2-v\partial_v)-ikv$ acting on $L^2(\mu)$. Let $V_s$ be stationary OU with covariance $e^{-\nu|s-r|}$, $I_t=\int_0^t V_sds,\ r=e^{-\nu t}$. Conditional Gaussian $I_t$ given $V_0=v,V_t=w$ has mean $d(v+w)$, $d=a_\nu/(1+r)=\tanh(\nu t/2)/\nu$, and variance $2b_\nu-2a_\nu^2/(1+r)$, by covariance inversion of the two endpoints. It equals $2(\nu t-2\tanh(\nu t/2))/\nu^2$. Feynman–Kac for phase $e^{-ikI_t}$ (Itô on smooth inputs, contractive extension) therefore factors
$$
 P_t^k=e^{-C_{\nu,k}}\,M_d P_t^0 M_d,\quad
 M_d g=e^{-ikdv}g,\qquad C_{\nu,k}=\frac{k^2}{\nu^2}(\nu t-2\tanh(\nu t/2)).
$$
Indeed conditioning on endpoints separates the common Gaussian phase variance and two unitary phase multipliers. OU $P^0$ has norm 1 by Jensen and invariance, attained on constants. Hence
$$
             \|P_t^k\|_{L^2(\mu)\to L^2(\mu)}=e^{-C_{\nu,k}},
$$
attained at $g=e^{ikdv}$. The cubic coefficient is **$1/12$**, not the density-functional $1/3$, by Taylor expansion at $\nu t=0$. At the same crossover $C\to c^3/12$. These exact norm identities distinguish observables even for the same PDE.

## 2. Fourier–Hermite mode calibration and self-consistent linear response

For initial $h_0=\mu$, actual passive mode $h_k(t,v)=e^{-D_{\nu,k}}\mu(v)e^{-iq_t v}$, $q_t=k a_\nu(t)$, satisfies the equation directly because $q'=k-\nu q,\ A'/A=-\nu q^2$. Its density is $\exp(-D_{\nu,k}-q_t^2/2)=\exp(-k^2 b_\nu)$ by $b_\nu=a_\nu^2/2+\nu\int a_\nu^2$. With orthonormal probabilists' Hermite basis $H_m/\sqrt{m!}$, its coefficients are $A e^{-q_t^2/2}(-iq_t)^m/\sqrt{m!}$ by the Gaussian generating function. Dividing squared coefficients by their sum $A^2$ gives exactly Poisson law of mean $q_t^2$. With $\nu=0$, $q_t=kt,\ A=1$: density decays by phase mixing while high Hermite energy moves to orders $(kt)^2$ without total loss.

For self-consistent linearized repulsive VPFP, convention $\partial_xE=\rho$ on nonzero modes, $E_k=-i\rho_k/k,\ \rho_k=\int h_k$, source $-E\partial_v\mu=Ev\mu$. If $h_k=\mu\sum_m c_m H_m/\sqrt{m!}$, then
$$
 \dot c_m=-ik(\sqrt m\,c_{m-1}+\sqrt{m+1}\,c_{m+1})-\nu m c_m+E_k\delta_{m1}.
$$
Using skew transport and cancellation between $m=1$ field source and derivative of $|c_0|^2/k^2$, we get
$$
 \frac d{dt}\left(\sum_m|c_m|^2+|c_0|^2/k^2\right)
       =-2\nu\sum_m m|c_m|^2 .
$$
For sufficiently regular solutions or matched finite Galerkin closure this is exact. No collisionless entropy production inferred.

Duhamel at final $\eta=0$ with passive propagator and Fourier source $-(\eta/k)\rho_k(s)e^{-\eta^2/2}$ gives actual linear Volterra equation
$$
 \rho(t)=R(t)-\int_0^t K(t-s)\rho(s)ds,\quad R=e^{-D_{\nu,k}}\widehat h_0(ka_\nu),\quad
 K=a_\nu e^{-k^2b_\nu}.
$$
Since $b'=a,\ b(\infty)=\infty,\ b(0)=0$, $\int_0^\infty K=k^{-2}$ for all $\nu\ge0$ (use limits at zero). For $|k|\ge2$, the integral equation is a contraction in sup norm on any finite interval. Thus $\|\rho-R\|_\infty\le\|R\|_\infty/(k^2-1)$. Take moving data $h_0=\mu e^{iq_*v}$, $q_*=ka_\nu(T)$, so $R(t)=e^{-D_{\nu,k}(t)}e^{-(ka_\nu(t)-q_*)^2/2},\ \|R\|_\infty\le1$. At $T=(\nu k^2)^{-1/3}$, $D\le1/3$, giving
$$
 |\rho(T)|\ge e^{-1/3}-1/(k^2-1)>0,
$$
even though initial $\rho(0)=e^{-q_*^2/2}\to0$ as $\nu\to0$, and every fixed initial Hermite coefficient tends to zero. At $\nu=0$ take $T\to\infty$. Real data obtained by adjoining conjugate spatial mode. This is genuine self-consistent **linear delayed rephasing** with fixed weighted $L^2$ norm but increasingly oscillatory initial velocities. No contradiction to nonlinear damping theorems for data uniformly bounded in stronger regularity norms.

## 3. Actual externally kicked echoes with diffusion and drag

Start one complex mode $e^{ikx}g(v)$ with $\int g=1$ (Schwartz). At $T>0$ apply prescribed Hamiltonian kick $(x,v)\mapsto(x,v+\alpha\sin(\ell x))$, $\ell>k>0$ integers, not self-consistent Poisson forcing. This is the time-one map of the corresponding spatial potential in the momentum-only dynamics. Free transport between kicks. Post-kick Fourier velocity is multiplied by $e^{-i\eta\alpha\sin(\ell x)}=\sum_j J_j(-\alpha\eta)e^{ij\ell x}$, Bessel generating identity. Target $n=k+j\ell$ after time $\tau$ has collisionless density $J_j(-\alpha n\tau)\widehat g(kT+n\tau)$. For $\ell>2k,\ n=k-\ell$, exact rephasing at $\tau=kT/(\ell-k)$ yields $-J_1(\alpha kT)$. Choose $\alpha=1/(kT)$, so $|J_1(1)|>7/16$ from its alternating series $1/2-1/16+\cdots$. If $g=\mu$, density at kick time tends Gaussian-small as $T\to\infty$ but response is fixed and kick tends zero. Use conjugate mode for reality; homogeneous background and $-k$ cannot alias this sideband if $\ell>2k$. Taking sufficiently small multiple on a positive Maxwellian yields nonnegative initial data. This is a prescribed-force echo, not nonlinear echo creation by self-consistency.

Insert pure diffusion on both free legs. Exact output becomes
$$
 J_j(-\alpha n\tau)\widehat g(kT+n\tau)
 \exp\{-\nu[\int_0^T(n\tau+ks)^2ds+n^2\tau^3/3]\}.
$$
At the same resonant time it is
$$
 -J_1(\alpha kT)\exp[-\nu k^2T^3\ell/(3(\ell-k))].
$$
This is sharp cubic attenuation, with nontrivial crossover on $T\asymp\nu^{-1/3}$: below it the echo survives, above it this specified mode is suppressed, no arbitrary nonlinear cascade claim.

With OU drag, final evaluation before kick is $\eta=n a_\nu(\tau)$, pre-leg initial argument is $e^{-\nu T} n a_\nu(\tau)+k a_\nu(T)$. Exact rephasing occurs iff
$$
 a_\nu(\tau)=k(e^{\nu T}-1)/[\nu(\ell-k)] ,
 \qquad
 \tau=-\nu^{-1}\log(1-k(e^{\nu T}-1)/(\ell-k)).
$$
Finite positive $\tau$ exists exactly when $T<\nu^{-1}\log(\ell/k)$. Drag therefore imposes a finite *exact center-rephasing* ceiling absent pure diffusion. At resonance the pre-damping exponent is $\nu k^2\int_0^T((e^{\nu s}-1)/\nu)^2 ds$, plus $D_{\nu,n}(\tau)$ for post leg. Bessel argument is $\alpha k(e^{\nu T}-1)/\nu$; choose its value one. For fixed modes and $\nu T\to0$, $\tau/T\to k/(\ell-k)$, total exponent asymptotic to the pure-diffusion expression, by uniform Taylor estimates in both legs. No existence statement above the ceiling for nearby nonexact echoes.

## 4. Relativistic VM: finite velocity hierarchy blindness at an exact time-jet order

Consider actual relativistic VM with neutralizing homogeneous background on the three-torus, $\lambda=1,\nu=0$, momentum $p$, velocity $u=p/\sqrt{1+|p|^2}$. For any fixed finite moment order $r\ge1$ there are two smooth nonnegative compact-momentum initial states with equal local velocity-polynomial moments up to degree $r$, identical fields $E=B=0$, yet nonidentical electric-field time jets first at order $r+1$.

The map $p\mapsto u$ diffeomorphically maps $\mathbb R^3$ to open unit ball, Jacobian $(1+|p|^2)^{-5/2}$ (radial eigenvalue $q^{-3}$, two transverse $q^{-1}$). Choose radial smooth nonnegative compactly supported $\widetilde F$ inside the ball, positive on support of a smaller nonzero smooth radial bump $\phi\ge0$. Set $\widetilde g=(-1)^{r+1}\partial_{u_1}^{r+1}\phi$ and pull both densities back to $p$ with this Jacobian, giving $F,g$. Then $g/F$ bounded on their support and both even in transverse momenta. Integration by parts in velocity gives $\int u^\alpha g\,dp=0$ for every multiindex $|\alpha|\le r$, but
$$
       \int u_1^{r+1}g\,dp=(r+1)!\int\phi\,du>0 .
$$
Take stationary reference $F,E=B=0$ with background $\rho_b=\int F$, and perturbed data $f_0=F+\epsilon\cos(kx_1)g$, $\epsilon>0$ small enough for positivity. Its charge and current identical initially, satisfying both Gauss constraints.

A smooth local solution exists by the usual local classical theory; a direct longitudinal reduction is also possible. Transverse parity gives $j_2=j_3=0$ and independence of $x_2,x_3$. Solve scalar transport $\partial_t f+u_1\partial_{x_1} f+E_1\partial_{p_1} f=0$ with $E_1=\bar E+\mathcal P(\rho-\rho_b)$ ($\mathcal P$ zero-mean periodic primitive), $\bar E'=-\langle j_1\rangle$. Continuity yields $\partial_tE_1=-j_1$, curl zero and $B=0$, genuinely VM. For local construction, characteristic Picard on bounded Lipschitz trial $E_1$ has momentum support bounded by initial radius plus $T\|E_1\|_\infty$; density/current bounded by support volume and conserved sup norm. Reconstruction gives bounded field and spatial derivative, preserving a fixed ball for small $T$. Gronwall on characteristic differences gives $O(T)\|E-E'\|_\infty$ and hence contraction after integrating on common bounded momentum support and taking primitive/mean. Smoothness to any prescribed finite order follows from differentiated characteristic equations and $\partial_x E=\rho-\rho_b$: the $q$-th spatial derivative of $E$ involves only $q-1$ derivatives of $f$, giving uniform derivative bounds inductively on finite local intervals, with time derivatives from the equations. No global non-autonomous result required.

Inductively if field jets through order $s-1$ vanish, the $s$-th initial Vlasov derivative equals $(-u\cdot\nabla_x)^s f_0$. Current derivative at order $s$ is a velocity moment of degree $s+1$; for $s\le r-1$ it vanishes. Maxwell therefore gives all field jets through order $r$ zero. At order $r+1$,
$$
 E_1^{(r+1)}(0,x)=-\epsilon(-\partial_1)^r\cos(kx_1)(r+1)!\int\phi\,du\ne0.
$$
The reference field is identically zero. Thus no fixed local finite velocity-moment hierarchy reconstructs even the first omitted field jet; a six-dimensional marked current must retain adequate phase dynamics. This is not a finite-energy blowup or a general damping counterexample.

We credit classical phase mixing and known nonlinear/linear comparators (firewall.md); the exact norm and echo subtype distinctions are calibrations. Exact verification tests power series coefficients, finite Hermite flux identities, echo resonance scalars, integration by parts and Jacobian polynomials, not nonlinear PDE regularity.
