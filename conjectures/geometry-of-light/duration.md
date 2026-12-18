# A time bound on a high-compactness annulus

**Working estimate.** This uses the equation absent from [the algebraic obstruction](barrier.md). In a smooth polar chart let the entire spacetime rectangle $[t_0,t_1]\times[R,2R]$ satisfy

$$
0<\delta\le F\le 1/12.
$$

Assume trace-free matter with $0\le p_r\le\rho$ and $j^2\le\rho p_r$ as for a massless gas. Only on the two time slices $t=t_0,t_1$ require $|j|\le\eta\rho$ across the annulus, $0\le\eta\le1$. The choice $\eta=1$ always works. Write $N=e^\mu$ for the lapse. The proper time elapsed at fixed radius $5R/4$ obeys

$$
\boxed{\displaystyle
\int _ {t_0}^{t_1}N(t,5R/4)\thinspace dt\le\frac{\eta R}{2\delta}.}
$$

Thus the whole annulus cannot remain this compact while coming arbitrarily close to zero radial flux at two separated times, at fixed $\delta$. In particular, it cannot have identically zero flux at two distinct such times. Large gradients in matter density are allowed. A high-compactness region restricted to a thin moving shell need not meet the hypotheses.

## Conservation with the quadratic terms canceled

Use the [polar conventions](dynamic.md) and write $x=M/r=(1-F)/2$, $D=4\pi r^2\rho$, $P=4\pi r^2p_r$, $J=4\pi r^2j$ with outward flux positive. Here $P$ is the radial pressure variable, distinct from the transverse variable in [the coupled argument](coupled.md). Set $E=e^{\mu+\lambda}=N/\sqrt F$. The exact radial momentum equation is

$$
\boxed{\displaystyle
\partial_t(J/F)+\partial_r(EP)=\frac Er\left[D-P-\frac{x}{F}(D+P)\right].}
$$

Indeed the divergence of $T^a{} _ r$ gives the two derivatives on the left. The volume density is $Nr^2\sin\theta/\sqrt F$, and $T^t{} _ r=e^{\lambda-\mu}j$. The source is $\tfrac12 T^{ab}\partial_r g _ {ab}$ times the volume density. Using trace zero gives $D-P$ from the two angles. The remaining terms in the bracket are $-r\mu_r D+r\lambda_r P$. Substituting $r\mu_r=(x+P)/F$, $r\lambda_r=(D-x)/F$ cancels the $DP$ terms exactly.

Both polar constraints give $E_r=E(D+P)/(rF)\ge0$. Therefore

$$
\partial_t(J/F)+\partial_r(EP)= -\frac{1-3F}{2}E_r-\frac{2EP}{r}
\le -\frac38 E_r.
$$

This is an exact use of the redshift gradient to count the negative source.

## Integrate across the annulus

Take the continuous piecewise linear weight $\psi$ rising from zero at $R$ to one at $r_0=5R/4$ and constant thereafter. Put $Q(t)=\int_R^{2R}\psi J/F\thinspace dr$. The outer pressure has a favorable sign. Integration by parts yields

$$
Q'\le\int_R^{r_0}\frac{4EP}{R}\thinspace dr
-\frac38\big[E(t,2R)-E(t,r_0)\big].
$$

Since $2P\le D+P$, the first term is at most $(2/R)\int_R^{r_0}r F E_r\thinspace dr\le(5/24)E(t,r_0)$. On the outer segment

$$
\int _ {r_0}^{2R}D\thinspace dr=M(t,2R)-M(t,r_0)\ge(11/12-5/8)R=7R/24 .
$$

Thus $\log(E(t,2R)/E(t,r_0))\ge(6/R)\int _ {r_0}^{2R}D\thinspace dr\ge7/4$. As $e^{7/4}>5$, this gives $Q'\le-(31/24) E(t,r_0)$. At each endpoint $|Q|\le\eta R/\delta$ by $M(t,2R)\le R$ and nonnegative mass. Integrating and using $N(t,r_0)\le E(t,r_0)/\sqrt{12}$ proves the stated estimate since $48/(31\sqrt{12})<1/2$.

This controls a spacetime slab by momentum flux on only two slices. No small-pressure bound at intermediate times was used. A sequence of rapid oscillations that retains the same high-compactness annulus cannot evade the integrated sign. Repeated moving layers and their contributions to [the affine stretch](moments.md) remain to be controlled. Integration on a null cone produces additional boundary fluxes. Their sign needs separate analysis.
