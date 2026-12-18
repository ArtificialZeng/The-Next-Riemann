# A boundary formulation without symmetry

**Working results.** These arguments address [04](04-rays.md) on the full class of regular diamonds. The metric is fixed and smooth unless a family is explicitly mentioned. We use transversality of the two null boundaries at the waist, smooth immersed cones with no cuts through the waist, and a compact globally hyperbolic diamond. No spherical symmetry or field equations enter. Quantities below are geometric phase volumes, with directions retained even when several images share a position.

## First, the single-experiment loophole closes

For every individual diamond in the stated class, $\mathcal I(D)<\infty$. The question concerns uniformity over families.

Normalize a crossing momentum to unit energy at its entry relative to a smooth future timelike unit field. Null geodesics in the compact diamond then have energies bounded above and away from zero, with constants depending on the diamond. Indeed in a smooth temporal coordinate $t$, the derivative of $\log E$ along a ray with respect to $t$ is a smooth bounded function of position and normalized direction. This follows by differentiating $E=-p\cdot N$ and dividing by $E\thinspace dt/d\lambda$. The numerator and denominator are homogeneous of degree two and the denominator is strictly positive on the compact normalized bundle. Use the same time function to parametrize convergence of segments.

Write $b=sj _ {\ast}/j$ and let $w _ \pm=b _ \pm |p\cdot k _ \pm|$ be the costs at the lower and upper boundaries. With generators normalized to unit initial energy, $j/s$ extends positively to each directional tip. Thus $b$ has finite positive bounds on each closed cone with the tip directions distinguished.

If $w _ -+w _ +$ tends to zero, take convergent subsequences of entry and exit data including the generator directions. The limiting ray is tangent to the entry generator, since orthogonal null vectors are proportional. Uniqueness makes it follow that generator up to the waist. This also works for entry at the vertex by the directional normalization. Its first possible intersection with the other boundary is at the waist. It cannot continue inside the closed diamond past that transverse crossing. If the limiting segment has zero duration, its common endpoint must also be at the waist. There the upper generator is transverse, contradicting $w _ +\to0$. Convergence follows from the geodesic ODE on the compact normalized bundle, and the positive limiting energy rules out a zero tangent.

Hence $w _ -+w _ +\ge c_D>0$ in entry normalization. The entry flux of momenta with bounded energy is finite, since the angular bundle and affine lengths are bounded and the cone area density vanishes quadratically at the tip. This proves the assertion without assuming any uniform bound for $c_D$.

## Measure the scattering map

Label the generators of each cone by local coordinates $\theta$ on its tip sky. Use the parameter

$$
\tau(s,\theta)=\int_s^{s _ {\ast}(\theta)}\frac{d\sigma}{b(\sigma,\theta)} .
$$

Set $t _ -=\tau _ -$ and $t _ +=-\tau _ +$ on the two boundaries. The restriction of the future momentum covector to either boundary takes the form

$$
p| _ {T\mathcal N _ \pm}=w _ \pm(dt _ \pm+y _ {\pm,A}\thinspace d\theta _ \pm^A).
$$

Indeed $p\cdot k _ -<0$ and $p\cdot k _ +>0$. At each transverse intersection the null constraint determines the missing component uniquely. Every finite $y$ and $w>0$ at an interior point of a cone specify a crossing direction and scale. The actual entry and exit directions, rather than the positions alone, give a one-to-one scattering map $S$ on these five-dimensional variables up to null sets. Tip and seam events can be omitted.

Write $d\mu _ \pm=|dt _ \pm\thinspace d^2\theta _ \pm\thinspace d^2y _ \pm|$ for the absolute coordinate volume in these variables. The product of angular position and cotangent measures is invariant under sky coordinate changes. The boundary Liouville measure is $w _ \pm^2dw _ \pm d\mu _ \pm$ by the ordinary fiber change of variables. Geodesic transport preserves it. One way to see this is that the canonical one-form evaluated on variations of a null ray is unchanged from entry to exit. For a variation field $J$ its contracted derivative is $\partial _ \lambda(p\cdot J)=\tfrac12\partial _ {\rm var}(p\cdot p)=0$, and moving an endpoint along the ray contributes zero. This also explains the link with [Chernov and Nemirovski's redshift and contact forms](https://arxiv.org/abs/1709.01741), where the sections are spacelike.

Put $\rho=w _ +/w _ -$ and let $J_S$ be the absolute Jacobian with respect to these two measures. Homogeneity gives

$$
S^{\ast}d\mu _ +=J_S\thinspace d\mu _ -,\qquad J_S=\rho^{-3},\qquad
\mathcal I=\int\frac{d\mu _ -}{(1+\rho)^3}
=\int\frac{J_S}{(1+J_S^{1/3})^3}\thinspace d\mu _ - .
$$

Here the radial integration is $3\int_0^{1/(1+\rho)} w _ -^2dw _ -$. The ratio $\rho$ includes the cone area factors. It is generally different from the redshift of a fixed pair of physical observers.

## Equivalent uniform question

Define

$$
\mathcal O=\int\min(1,J_S)\thinspace d\mu _ -
=\mu _ -\lbrace \rho\le1\rbrace +\mu _ +\lbrace \rho\circ S^{-1}>1\rbrace .
$$

Count ties on the entry side only. Then

$$
\boxed{\quad \mathcal O/8\le\mathcal I\le\mathcal O .\quad}
$$

This is the scalar inequality $\max(1,\rho)\le1+\rho\le2\max(1,\rho)$. Thus 04 is **equivalent** to a uniform bound on the sum of two volumes measured at the endpoints. Neither the entire sky of directions at one position nor an isolated highly redshifted image settles that question. An unbounded family must have a growing volume on at least one of the two sides after the larger cost is normalized to one.

Equivalently let $N _ -(t)=\mu _ -\lbrace \rho\le t\rbrace$. Layer cake gives $\mathcal I=3\int_0^\infty N _ -(t)(1+t)^{-4}dt$. In contrast to arbitrary distribution functions, a single cut at $t=1$ suffices **if both boundary measures are used**. Reversing the time orientation exchanges the measures and inverts the ratio.

## Exact flat check

Take a unit flat diamond, entry radius $q\in(0,1)$, $a=\tan(\alpha/2)$ for the angle from the outgoing generator, and $y=|y _ -|=q/a$ in the unit sky metric. Here $b=1$, $t _ -=1-q$, and the spatial angular momentum divided by the entry cost is $y$. With $t=1-q$, elementary null flight gives

$$
q'=\frac{1+t^2a^2}{1+ta^2},\qquad
\frac{y'}y=\rho^{-1}=\frac{a^2(1+t^2 a^2)}{(1+ta^2)^2}.
$$

For example the impact parameter is $2qa/(1+a^2)$ and the conserved retarded projection at exit is $2(1+ta^2)/(1+a^2)$, which give the displayed formulas. The angular frames rotate along great circles, preserving their angular volume at fixed $q,y$. Direct differentiation gives $|\partial(q',y')/\partial(q,y)|\thinspace y'/y=\rho^{-3}$.

The condition $\rho\le1$ reduces to $q\ge1/2$ and $y^2\le q^2(2q-1)$. Therefore

$$
\mu _ -\lbrace \rho\le1\rbrace =4\pi^2\int _ {1/2}^1 q^2(2q-1)\thinspace dq=\frac{17\pi^2}{24},\qquad
\mathcal O _ {\rm flat}=\frac{17\pi^2}{12}.
$$

Time reflection gives the second equality as the tie set has measure zero. The independently integrated $\mathcal I _ {\rm flat}\simeq3.4190272928$ lies between $\mathcal O _ {\rm flat}/8$ and $\mathcal O _ {\rm flat}$. The [reproduction script](check.py) verifies the rational Jacobian, threshold and integrals.
