# Two-parameter collective-field × collision carrier: an exact energy compatibility obstruction

A parameter family must not identify different kinematics by notation. Use three momentum coordinates $p$, $q(p)=\sqrt{1+|p|^2}$, $u=p/q$. On the torus a one-species model requires a neutralizing background $\rho_0$ (or total neutral multispecies charge). For a smooth rapidly decaying distribution with mass density $\rho=\int f\,dp$, current $j=\int uf\,dp$, type
$$
 \partial_t f+u\cdot\nabla_x f+\lambda(E+u\times B)\cdot\nabla_p f=\nu C(f,f),
 \quad
 \partial_t E-\nabla\times B=-\lambda j,\quad
 \partial_t B+\nabla\times E=0,
 \quad\nabla\cdot E=\lambda(\rho-\rho_0),\quad\nabla\cdot B=0 .
$$
Here $\lambda$ scales both source and force; a signed species charge can similarly be included. Work on intervals of smooth existence only. On $\mathbb R^3$ use finite total field energy and decay/integrable flux instead. The collision operator must preserve mass for constraint propagation.

For the collisionless part, $\nabla_p\cdot(E+u\times B)=0$ since $u=\nabla_p q$ has curl zero. Thus
$$
 \partial_t\rho+\nabla_x\cdot j=0,\qquad
 \partial_t\int qf\,dp+\nabla_x\cdot\int pf\,dp
  =\lambda E\cdot j+\nu\int q C(f,f)\,dp .
$$
The magnetic work vanishes because $(u\times B)\cdot u=0$. Maxwell's equation gives
$$
 \partial_t\tfrac12(|E|^2+|B|^2)+\nabla\cdot(E\times B)=-\lambda E\cdot j .
$$
Consequently total relativistic energy changes by the collision contribution alone. A general velocity test $\phi(p)$ satisfies the local balance
$$
 \partial_t\int\phi f+\nabla_x\cdot\int u\phi f
  =\lambda\int \nabla_p\phi\cdot(E+u\times B)f\,dp+\nu\int\phi C(f,f)\,dp .
$$
The momentum test $\phi=p_i$ yields the usual Lorentz force $\lambda(\rho E+j\times B)_i$ if collisions preserve momentum. Smooth local solutions of the ordinary collisionless RVM have the standard Glassey–Strauss continuation criterion for bounded momentum support (not an energy-only criterion). These identities are exact integrations by parts, not a proof of global regularity. The same calculations on a torus use $\int\rho=\int\rho_0$ in Gauss's law.

## The incompatibility theorem

**Theorem.** If the collision term is the ordinary nonrelativistic Landau operator with $a(z)=|z|^{\gamma+2}(I-zz^\top/|z|^2)$, $-3\le\gamma\le0$, there exist smooth rapidly decaying even homogeneous momentum distributions with zero current for which $\int q(p)C(f,f)\,dp>0$. In particular the naive collective-field $\lambda$ × *ordinary* Landau $\nu$ interpolation is not the relativistic energy-conserving plasma. It does not contain two physical marginals of the stated form.

With $b(z)=\partial_j a_{ij}(z)=-2|z|^\gamma z_i$, the symmetric weak kernel for the test $\phi$ is
$$
 W_\phi(v,w)=a(z):(\nabla^2\phi(v)+\nabla^2\phi(w))
                   +2b(z)\cdot(\nabla\phi(v)-\nabla\phi(w)),
 \qquad \int \phi C(f,f)=\tfrac12\iint ff_*W_\phi.
$$
At $v=re_1,\ w=0,\ r>0,\ q_r=\sqrt{1+r^2}$, the transverse Hessian of $q$ is $q_r^{-1} I_2$ and at zero it is $I_2$. Hence
$$
 W_q(re_1,0)=2r^{\gamma+2}(1+q_r^{-1})-4r^{\gamma+2}q_r^{-1}
              =2r^{\gamma+2}(1-q_r^{-1})>0 .
$$
At $v=re_1,w=-re_1$, instead, the two transverse Hessians coincide and the same drift cancels exactly, $W_q=0$. This conclusion is unaffected by a positive overall kernel normalization. For Coulomb and $r=4/3,\ q_r=5/3$, the first weak kernel is exactly $3/5$.

Let $G_{\sigma,c}$ denote a Gaussian with covariance $\sigma^2I_3$ and mean $c$. For $0<b_0<1/2$ set
$$
 f_\sigma=(1-2b_0)G_{\sigma,0}+b_0 G_{\sigma,re_1}+b_0G_{\sigma,-re_1}.
$$
Each self-collision term of an individual component is zero: an isotropic Maxwellian is collision equilibrium. Cross terms for different means converge to the above weak kernels as $\sigma\downarrow0$. To justify this even for Coulomb, away from $z=0$ the weak integrand is continuous; $\nabla q$ is Lipschitz and Hessian bounded, so $|W_q|\lesssim |z|^{\gamma+2}$, locally integrable even at $\gamma=-3$. On $|z|\le r/2$ the Gaussian density of $z$ in a different-mean pair is exponentially small in $\sigma^{-2}$ times $O(\sigma^{-3})$. Outside that ball use convergence in probability and Gaussian moment bounds. Thus
$$
 \lim_{\sigma\to0}\int q C(f_\sigma,f_\sigma)
 = 2b_0(1-2b_0)\,W_q(re_1,0)>0 .
$$
Since $f_\sigma$ is even, $j=0$ with neutralizing constant background and initial $E=B=0$; field energy derivative initially zero. Any sufficiently regular local solution of the naive hybrid model has strictly positive initial total relativistic energy derivative for small $\sigma$ and $\nu>0$. At the algebraic level the derivative is already a nonzero collision functional of an unconditionally given smooth density. No global hybrid existence is assumed.

The ordinary classical Landau operator preserves $\int |p|^2 f$, not $\int qf$. A physical relativistic model must instead use the relativistic Beliaev–Budker/Landau kernel with its own collision invariants; at $\lambda=0$ it retains *relativistic* transport and collision geometry, not the ordinary Coulomb/inhomogeneous continuation endpoint. Alternatively, replace $u$ by $p$ and couple to the corresponding electric current; this no longer specializes to the relativistic Vlasov–Maxwell problem. Ordinary Vlasov–Poisson–Landau has consistent nonrelativistic energy, but its collisionless repulsive Vlasov–Poisson existence endpoint is not an independent unsolved generic regularity pillar. Its damping statements require stability/smallness and sufficient phase-space regularity (see firewall). Large-data uniform damping without hypotheses is false in the presence of persistent traveling waves.

The verifier uses rational points on the hyperbola $q^2-r^2=1$, directly checks transverse moment/weak kernel identities, drift, and the limiting mixture coefficient. This is not a proof of existence for any interacting two-parameter family.
