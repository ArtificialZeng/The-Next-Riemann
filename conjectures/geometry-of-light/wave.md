# Adversarial test · A gravitational lens acting in opposite transverse directions

This is an analytic check of [04](04-rays.md) on plane-wave patches. Exact plane waves are not asymptotically flat. The estimate is local and also applies to any diamond isometric to such a patch with the stated regularity. The reference for the coordinate change is [Harte and Drivas, §II, pp. 5–6](https://arxiv.org/pdf/1202.0540#page=5). The estimates below are working derivations.

## Ray coordinates

Consider the Rosen metric

$$
-2\thinspace du\thinspace dv+dx^\top G(u)\thinspace dx,\qquad x\in\mathbb R^2,\quad G>0,
$$

and tips $(0,0,0)$ and $(1,1,0)$. Use the whole patch between these levels without transverse identifications. Put $B(u)=\int_0^u G^{-1}dt$. A constant transverse linear change of coordinates makes $B(1)=I_2$. Suppose in these coordinates

$$
c I_2\le B'(u)\le C I_2,\qquad 0<c\le C.
$$

Assume that the cones have nonnegative expansion to their waist. Thus each magnification factor $j _ {\ast}/j$ in 04 is at least one.

Except for the measure-zero direction $du=0$, each future ray has constants $E=du/d\lambda>0$, $p\in\mathbb R^2$, $x_0\in\mathbb R^2$, $v_0\in\mathbb R$, with

$$
x=x_0+Bp,\qquad 2v=2v_0+p^\top Bp .
$$

Use $\lambda$ as affine parameter. On the null transversal $u=0$ the canonical momenta are $(-E,Ep)$ conjugate to $(v_0,x_0)$, so the measure is $dv_0\thinspace d^2x_0\thinspace E^2dE\thinspace d^2p$. This labels rays by continuation to the transversal in the plane-wave metric, even when that point is outside the diamond. Only segments inside it matter.

Minimizing $\int x'^\top Gx'\thinspace du$ between fixed transverse endpoints gives the cone tests $2v\ge x^\top B^{-1}x$ and $2(1-v)\ge x^\top(I_2-B)^{-1}x$. Substitution gives

$$
a=2v_0\ge x_0^\top B^{-1}x_0,\qquad
b=2-2v_0-|p|^2\ge(x_0+p)^\top(I_2-B)^{-1}(x_0+p).
$$

These inequalities must hold at a common $u$. The first right side decreases and the second increases. Denote equality at entry by $u _ -$ and at exit by $u _ +$.

## A bound independent of derivatives of the metric

Use $s=u$ on the lower cone and $s=1-u$ on the upper cone. At $E=1$ the lower uncorrected cost is

$$
\frac{u _ -}{2}x_0^\top B^{-1}B' B^{-1}x_0\ge\frac{c}{2C}a
$$

with matrices evaluated at entry. This follows either from the scalar product of two null tangents, or by differentiating the lower cone test along the ray, since $uB'\ge(c/C)B$. The upper expression uses $1-u _ +$, $I_2-B$, $x_0+p$ and is at least $cb/(2C)$.

At a common $u$, put $z=x_0+Bp$. Completing squares gives

$$
a+b\ \ge\ |p|^2+z^\top[B^{-1}+(I_2-B)^{-1}]z\ \ge\ |p|^2 .
$$

As $a+b=2-|p|^2$, this implies $|p|\le1$, $a+b\ge1$. The corrected unit $E$ cost is at least $c/(2C)$. Also $0\le v_0\le1$ and $|x_0|^2\le2v_0$. The label volume is at most $\int_0^1(2\pi v_0)\pi\thinspace dv_0=\pi^2$. Integrating $0<E\le1/W$ and multiplying by three yields

$$
\mathcal I(D)\le 8\pi^2(C/c)^3 .
$$

Only a common-time condition, a two-sided matrix distortion bound and the sign of expansion enter. Here $W$ is evaluated at $du/d\lambda=1$ on the transversal, not at unit observer frequency. The homogeneous phase volume is the same.

## An entire family up to its expansion threshold

As a singular comparison take a vacuum impulse in Brinkmann coordinates with transverse Jacobi equation $X''=H\delta _ {1/2} X$, $H=\mathrm{diag}(h,-h)$. The jump of $X'$ is $HX(1/2)$. The Jacobi matrix launched from zero with derivative the identity is

$$
J(u)=uI_2+\tfrac12 (u-1/2) _ + H .
$$

The area density beyond the impulse is proportional to $u^2-h^2(u-1/2)^2/4$. Nondecreasing area all the way to $u=1$ requires and suffices for $h^2\le8$. By reflection the opposite cone obeys the same condition. Generator segments reaching arbitrarily close to $u=1$ occur by taking transverse initial slope tending to zero. This is a stronger check than examining a single generic direction.

Choose the zweibein $F(u)=I_2+H|u-1/2|/2$, so $G=F^\top F$. This is continuous, obeys the same jump, and stays invertible for all these $h$. Write $d=\pm h/4$ for the two eigenvalue parameters. Before normalizing $B(1)$, the diagonal integrals at 1 are $1/(1+d)$. After normalization the eigenvalues of $B'$ are

$$
\frac{1+d}{(1+2d|u-1/2|)^2}\in[1-1/\sqrt2,\ (1-1/\sqrt2)^{-1}].
$$

Thus a **single finite bound** works even at the largest permitted impulse. The ideal impulse itself is neither smooth nor an admissible global solution. For smooth profiles with the same uniform distortion and expansion hypotheses the preceding proof applies without taking any distributional limit.

## Removing the distortion hypothesis for arbitrary plane-wave profiles

**Working proposition.** In a smooth plane-wave patch with null convergence, no conjugacy between either endpoint and any point through the opposite endpoint, and nonnegative expansion from both tips all the way to the waist, the above bound holds with absolute constants. This allows changing polarization, noncommuting tidal matrices and arbitrarily many pulses.

Use Brinkmann transverse coordinates $X$ with Jacobi equation $X''=H(u)X$, $H=H^\top$, $\mathrm{tr} H\le0$, on $[0,1]$. Place the tips on the central axis with longitudinal separation normalized as above. Let $J_0,J_1$ be Jacobi matrices vanishing at 0 and 1 respectively, each normalized by right multiplication to equal the identity at $m=1/2$. Put $S_i=J_i'J_i^{-1}$. These matrices are symmetric by conservation of the Wronskian, and

$$
(\mathrm{tr}S_i)'=\mathrm{tr}H-\Vert S_i\Vert _ F^2.
$$

The trace of $S_0$ is nonnegative and that of $S_1$ nonpositive. Indeed the central generator of each tip reaches the opposite $u$ level at the waist, and all transverse Jacobi systems depend only on $u$. Raychaudhuri from the tip gives $\mathrm{tr}S_0(m)\le4$ and $-\mathrm{tr}S_1(m)\le4$, by integrating $\theta'\le-\theta^2/2$ in the respective outward parameter. Thus

$$
\int_m^1\Vert S_0\Vert _ F^2du\le4,\qquad
\int_0^m\Vert S_1\Vert _ F^2du\le4 .
$$

On its indicated half, each $J_i$ has all singular values in $[K^{-1},K]$ with $K=e^{\sqrt2}$, by integrating the logarithmic derivative of $|J_i y|$ for fixed nonzero $y$ and using Cauchy–Schwarz.

The key is to use the cone **from the farther tip** on each half. On $[0,m]$ set $M(u)=\int_0^u J_1^{-1}J_1^{-T}\thinspace dt$. Reduction of order gives

$$
J_0(u)=J_1(u)M(u)M(m)^{-1}.
$$

Indeed $J_1 M$ solves the same Jacobi equation by symmetry of $S_1$, vanishes at zero and has the prescribed normalization after right multiplication. Define $F=J_0+J_1$. On the left,

$$
F=J_1\thinspace[M(m)+M(u)]M(m)^{-1}.
$$

Here $mK^{-2} I_2\le M(m)\le mK^2 I_2$ and $0\le M(u)\le M(m)$. Consequently $\Vert F\Vert \le 2K^5$ and $\Vert F^{-1}\Vert \le K^5$ in operator norm. On the right use $J_0$ and the integral from $u$ to 1 for identical bounds. This argument never diagonalizes two tidal matrices at once.

Since $F(m)=2I_2$ and $F'(m)$ is symmetric, $F^\top F'$ stays symmetric. Thus $F$ is an invertible Rosen frame on the whole interval, with $G=F^\top F$. The unnormalized $B'$ has spectrum in $[1/(4K^{10}),K^{10}]$. The same interval holds for the integral $B(1)$, so conjugating $B'$ by $B(1)^{-1/2}$ gives valid universal constants $c=1/(4K^{20})$ and $C=4K^{20}$. The bound is very loose but independent of the waveform.

This calculation controls a class of lensing tests. It uses the transverse translation symmetries to turn the geodesic equation into one matrix equation common to every ray. General gravitational lenses have no such symmetry. Controlling expansion on the two boundary cones alone does not give the same Jacobi equation on interior paths.
