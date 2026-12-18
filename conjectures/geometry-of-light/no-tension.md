# A two-sided theorem for conformally flat spherical diamonds

The later [sharp estimate](sharp.md) uses Step 1 and the first part of Step 2 below. It improves the exponential bound here to the optimal order $1/\kappa$.

**Working proof.** In the local class of [the scalar-flat calculation](scalar-flat.md) the uniform positive gap can be removed if the radial stress block is positive semidefinite. In particular this applies to massless Vlasov matter whenever a centered diamond has the smooth global spherical conformal chart used below. The companion [counterexample](tension.md) satisfies the dominant energy condition but fails this matrix condition. Neither argument addresses arbitrary nonspherical metrics.

## Statement

In coordinates $0\le u\le v\le1$ on a compact diamond let the metric be a smooth positive spherical multiple of the Minkowski metric, regular at the center, with zero scalar curvature. Assume $T=G/(8\pi)$ satisfies $T _ {uu},T _ {vv}\ge0$ and $T _ {uu}T _ {vv}\ge T _ {uv}^2$ everywhere. Then the integral $\mathcal I$ in [04](04-rays.md) has an absolute upper bound. No uniform compactness gap, derivative bound, or global history outside the diamond is assumed.

## Step 1. The pressure condition is an inequality on nested intervals

As derived in [scalar-flat.md](scalar-flat.md), the conformal factor is $(f(v)-f(u))/(v-u)$ for $f'>0$, normalized by $f(0)=0$, $f(1)=1$. Use one simultaneous fractional linear change of $u,v$ fixing the endpoints to arrange $f(1/2)=1/2$ instead of equalizing endpoint derivatives. Write $h=f^{-1}$, $A=f(u)$ and $B=f(v)$. Then

$$
r=(B-A)/2,\quad ds^2 _ {\rm radial}=-F^{-1}dA\thinspace dB,\quad
F(A,B)=\frac{(h(B)-h(A))^2}{(B-A)^2h'(A)h'(B)} .
$$

The radial equations give

$$
8\pi T _ {AA}=\frac{2F_A}{(B-A)F},\quad
8\pi T _ {BB}=\frac{-2F_B}{(B-A)F},\quad
8\pi T _ {AB}=\frac{2(1-F)}{(B-A)^2F}.
$$

Hence $F_A\ge0$, $F_B\le0$, $0<F\le1$ by the regular diagonal limit, and for $\chi=1-F$,

$$
(-\chi_A)\chi_B\ge\frac{\chi^2}{(B-A)^2}.
$$

For $0<A<B<1$, put $L=B-A$, $D=\min(B,1-B)$. Expand $[A,B]$ to $[0,B+D]$ along $[A(1-t), B+tD]$, $0\le t\le1$. If $\chi$ is positive at the start, its logarithmic derivative is at least $2\sqrt{AD}/(L+t(A+D))$ by the arithmetic-geometric mean inequality. Since $\chi\le1$ at the end,

$$
F(A,B)\ge1-\exp\left(-\frac{2\sqrt{AD}}{B+D}\right)
\ge \frac12\frac{2\sqrt{AD}}{B+D}.
$$

The exponent magnitude is at most 1. If $\chi=0$ initially the same conclusion is immediate. Thus for $B\le1/2$ we have $F\ge\frac12\sqrt{A/B}$, and for $B\ge1/2$ we have $F\ge\sqrt{A(1-B)}$. Both inequalities remain useful even when $F(0,1)$ tends to zero. The freedom to move the two endpoints at different speeds matters.

## Step 2. Integrate the cross-ratio kernel

For $0<x<y\le z\le1$,

$$
\int_0^x\int_y^z\frac{dB\thinspace dA}{F(A,B)(B-A)^2}
=\log\left(\frac{(h(z)-h(x))h(y)}{(h(y)-h(x))h(z)}\right).
$$

This follows by changing to $h(A),h(B)$. With $y=1/2,z=1$ the right side is $\log[(1-h(x))/(1-2h(x))]$. Since $F\le1$, comparison with the identity map shows $h(x)\ge x$ for $x<1/2$.

For $0<x<1/2$ now take $y=2x,z=1$. We bound the integral by an absolute constant. On the part where $B\le1/2$, use $F\ge\frac12\sqrt{A/B}$. Enlarging the integration range of the bounding kernel gives

$$
\int_0^x\int _ {2x}^\infty \frac{2\sqrt{B/A}}{(B-A)^2}\thinspace dB\thinspace dA
=8\int_0^1\int_0^{1/\sqrt2}\frac{ds\thinspace dt}{(1-s^2t^2)^2}
\le 8\int_0^{1/\sqrt2}\frac{ds}{(1-s^2)^2}<10 .
$$

Here $A=xt^2$ and $B=x/s^2$. On the remaining part $B\ge1/2$, use $F\ge\sqrt{A(1-B)}$ and $A\le B/2$. The integral is at most

$$
\int _ {1/2}^1\frac{dB}{B^{3/2}\sqrt{1-B}}
\int_0^{1/2}\frac{dy}{\sqrt{y}(1-y)^2}
=2\left(\sqrt2+\mathrm{arctanh}(1/\sqrt2)\right)<5 ,
$$

using $y=A/B$. Thus the cross ratio gives $1-h(x)/h(2x)\ge (1-h(x))e^{-15}\ge e^{-15}/2$. Take $\theta=1-e^{-15}/2$. Then $h(x)\le\theta h(2x)$ for the whole range, extending by continuity to $x=1/2$. Equivalently $f(\theta q)\ge f(q)/2$ for all $0<q\le1$. The entire argument applies equally to the reflected function $1-f(1-x)$ because its inverse is $1-h(1-x)$ and the stress inequality is reflection invariant.

## Step 3. Both endpoint weights survive

On either boundary denote the corresponding function by $f$ (reflect it at the upper boundary). We have $f(q)\le2q$ for all $q$ since $h(x)\ge x$ below the midpoint. As in [the companion calculation](tension.md) the ratio of curved to flat corrected endpoint weight is

$$
\frac{q^2}{f(q)^3}\int_0^q\frac{f(s)^2}{s^2}\thinspace ds
\ge\frac{(1-\theta)q}{4\theta f(q)}\ge\frac{e^{-15}}{16}.
$$

Here one integrates only over $\theta q\le s\le q$. Adding both costs, using flat covector measure, and integrating gives

$$
\boxed{\mathcal I\le(16e^{15})^3\mathcal I _ {\rm flat}.}
$$

**What the test isolates.** The argument allows approach to trapping at a boundary. It uses the stress inequality over all nested intervals, including pairs close to a vertex. Local information on the two boundary cones alone would not justify Step 1. For general spherical metrics, $r _ {uv}$ need not vanish and the simple cross-ratio kernel is lost. Determining its replacement under a controlled Weyl curvature is a natural next test.

## The sharp threshold for this class of stress inequalities

The full Gram inequality is stronger than necessary. Assume instead $T _ {AA},T _ {BB},T _ {AB}\ge0$ and

$$
\sqrt{T _ {AA}T _ {BB}}\ge\kappa\thinspace T _ {AB},\qquad 0<\kappa\le1.
$$

The constant must be the same across the family. Step 1 now multiplies the bound on $(\log\chi)'$ by $\kappa$, so the two lower bounds for $F$ acquire the factor $\kappa$. Step 2 replaces 15 by $15/\kappa$, and Step 3 yields

$$
\mathcal I\le (16 e^{15/\kappa})^3\mathcal I _ {\rm flat}.
$$

In a radial rest frame this condition is $p_r\ge-[(1-\kappa)/(1+\kappa)]\rho_E$. At a degenerate null stress use the component formulation directly. Thus any **fixed** margin above $p_r=-\rho_E$ suffices, including negative radial pressures. At $\kappa=0$ the [tension family](tension.md) is a counterexample. The distinction between zero and every fixed positive $\kappa$ is sharp for this local class. The dependence of the constant on $\kappa$ is not claimed sharp. A vanishing margin in a particular geometry is not sufficient to make its integral large.
