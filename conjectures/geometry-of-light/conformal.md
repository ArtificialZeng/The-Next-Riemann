# A counterexample to the local focusing version of 04

**Scope.** Drop the Einstein–Vlasov matter restriction, global completeness and asymptotic assumptions of [04](04-rays.md). Keep a smooth compact diamond with regular vertices, expanding cones and null convergence everywhere on the diamond. Even requiring the metric to be conformally flat and the cones to be shear-free, these hypotheses are insufficient for a universal bound. The example yields a whole family of rays of positive measure. It does not resolve the original conjecture.

## Fixed light paths, changing affine distances

For $m\ge1$ take the smooth spatially flat metric

$$
ds^2=A(t)^2(-dt^2+|dx|^2),\qquad A(t)=\mathrm{sech}(mt),
$$

with tips at $(\pm1,0)$, in a time slab containing the closed diamond. The waist at $t=0$ has fixed area $4\pi$. Every unparametrized null ray is a straight line. From either tip write $l=1-|t|$ along the cone. Its angular area density is $j^2=A^2l^2$ and its affine parameter can be chosen as $s=\int_0^l A^2\thinspace dl$. As $A$ increases toward the waist, both expansions are strictly positive and there are no cuts or conjugate points. The cone cross sections are round with zero shear.

For a flat null vector $k$ the rescaled Ricci tensor satisfies $\mathrm{Ric}(k,k)=2A\thinspace(A^{-1})''(k^t)^2=2m^2(k^t)^2$. This also follows from the conformal curvature formula in [Conformal Rigidity from Focusing, §3](https://arxiv.org/pdf/2106.09037#page=5). Thus the null convergence condition is satisfied, including away from the boundary.

Normalize a ray at time zero to spatial direction $n$ and energy one, so its transported momentum is $A^{-2}(1,n)$. At a cone intersection $k _ {\rm cone}$ is the corresponding flat generator multiplied by $A^{-2}$, up to sign. Therefore the one-end weight is

$$
w _ {\rm end}=\frac{s}{A^3 l}(1-\cos\alpha),\qquad
s=\frac{\tanh m-\tanh(m|t|)}{m}\le1/m ,
$$

where $\alpha$ is measured from the future-directed boundary direction.

## A lower bound from nearly tangential flight

On the central slice take $1-1/(8m)<|x|<1$ and $|n\cdot x/|x||\le1/2$. Put $d=1-|x|$. Both intersections occur within $2d$ of time zero. Indeed $|x\pm 2dn|\ge|x|-d=1-2d$ by projection on the initial radial direction. At the intersections $m|t|\le1/4$, $l\ge3/4$ and $A\ge\mathrm{sech}(1/4)> 9/10$. Consequently $w _ {\rm end}\le4/m$ and $W\le8/m$.

The volume in $d^3x\thinspace d\Omega_n$ of these data is at least $4\pi(7/8)^2(8m)^{-1}\cdot2\pi=49\pi^2/(64m)$. Hence

$$
\boxed{\mathcal I(D_m)\ge\frac{49\pi^2}{32768}m^2 .}
$$

The divergence is entirely compatible with every individual integral being finite. Transversality of the two cones, their shape as point sets, and the tracks of every null ray are unchanged throughout this family. Any argument using only those tracks and the sign of focusing is missing information.

## Why this does not refute 04

The scalar curvature is $6A''/A^3=6m^2(\cosh^2(mt)-2)$, nonzero at the waist. This violates the trace condition for a massless Vlasov source with $\Lambda=0$. The conformal factor also gives finite affine length to infinite coordinate times. Continuing it unchanged on all of Minkowski space violates completeness and asymptotic flatness. In the future interior the areal gradient obeys $F=1-r _ {\rm com}^2 m^2\tanh^2(mt)$, which becomes negative on round spheres inside the diamond for large $m$. The model has trapped spheres.

The [boundary map](boundary-map.md) uses measures defined by **affine** and angular area data, which change here. The unparametrized light paths alone cannot determine the bound. The [rigidity theorem, Theorem 2](https://arxiv.org/pdf/2106.09037#page=6) also prevents simply extending this nonconstant conformal rescaling on all of Minkowski space while retaining both null completeness and null convergence.

## Restoring an upper bound in the spatially flat FLRW class

Take an arbitrary positive smooth $A(t)$ on the same slab with $A(0)=1$ by constant rescaling. Assume $F\ge0$ on the two boundary cones, allowing marginal spheres. No field equation or energy condition is needed in this part. On either cone, with $l\in(0,1]$ from its tip, write $A_l=A(\pm(1-l))$. The condition on $F$ reads

$$
\left|d\log A_l/d\log l\right|\le1.
$$

For $0<u\le l$ this implies $A_u\ge A_l u/l$, and $A_l\le1/l$ by integrating to the waist. Consequently

$$
s(l)=\int_0^l A_u^2du\ge l A_l^2/3,\qquad
\frac{s(l)}{A_l^3 l}\ge \frac{1}{3A_l}\ge l/3 .
$$

For a central-slice unit-frequency ray the corresponding **flat uncorrected** end weights $l(1-\cos\alpha)$ add up to 2, independently of position and direction. Thus $W\ge2/3$ and

$$
\boxed{\quad\mathcal I\le(4\pi)^2/3\cdot(3/2)^3=18\pi^2.\quad}
$$

The proof does not require a uniform positive gap. It permits $F=0$ at any subset of cuts. In this restricted class the lower-bound family above must develop boundary spheres with $F<0$. This isolates a hypothesis which distinguishes the two calculations for exactly the same null tracks.
