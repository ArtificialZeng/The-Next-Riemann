# Signed curvature survives arbitrarily many circuits

**A test of the proof method for [04](04-rays.md).** In a static spherical lens the two-end product has a uniform positive lower bound under the hypotheses of [the static estimate](static.md). A ray that orbits arbitrarily often can have arbitrarily large **positive** curvature integral. The negative part can be essential even when the tip cones remain regular. This calculation does not require a gas to occupy the test ray.

## 1. The product bound in the entire static class

Write $Q=r/N$ for optical radius, $R$ for waist radius, and $c_0=(\sqrt3/2)^3$. In the static class $Q(r_2)\ge c_0 Q(r_1)$ for $r_2\ge r_1$, and $1/9\le F\le g\le1$. Use $b=L/E _ {\rm Killing}>0$, and let $\alpha,\beta$ be the angles of the ray from the future generators at entry and exit. Thus $\sin\alpha=b/Q _ -$ and $\sin\beta=b/Q _ +$. Subscripts indicate endpoints. The [strip formula](scattering.md) gives

$$
z _ -z _ +\ge \frac{R^2}{9r _ -r _ +}\tan(\alpha/2)\tan(\beta/2).
$$

Here $r _ \pm$ are areal radii. Since the lapse is nondecreasing, the following cases suffice.

* If both angles are at least $\pi/2$, their half-angle tangent product is at least one.
* If both are acute there must be an interior maximum of $r$. At this point $Q=b$ and the radius is at least both endpoint radii, so $\sin\alpha,\sin\beta\ge c_0$. The product is at least $c_0^2/4$.
* If only $\alpha$ is acute and there is a first outward turn, its radius gives $\sin\alpha\ge c_0$, hence the product is at least $c_0/2$. Without such a turn and with $r _ +\ge r _ -$, the product is at least $\sin\alpha/(2\sin\beta)=Q _ +/(2Q _ -)\ge c_0/2$. The remaining case is the time reverse. Equality with a right angle can also be treated by continuity.

It follows that $z _ -z _ +\ge c_0^2/(36qq')$ for $q=r _ -/R$, $q'=r _ +/R$. No sharp constant is claimed. Together with the [product identity](product.md), this controls the signed curvature excess even with indefinitely many radial turns.

## 2. An exact orbit in a vacuum exterior

Take a regular static body of mass $m>0$ whose surface lies strictly inside $3m$, with Schwarzschild exterior. Only the exterior $r\ge3m$ is used for the trajectory. Such a comparison is motivated by [Andréasson, Fajman and Thaller, Theorem 3.2, Proposition 3.4 and Remark 3.5](https://arxiv.org/pdf/1511.01290#page=8). Their thin shells have compactness above $4/5$ somewhere, a support ratio tending to one, and a Schwarzschild exterior. For sufficiently thin shells $R_1<3m$ follows from $R_1/R_0<6/5$ and $m>2R_0/5$. We use only finite regularity for the local comparison. Permanently bound matter is excluded by the original scattering requirement.

Let $R>6m$ and choose a centered diamond with waist $(t,r)=(0,R)$. In the exterior $N=\sqrt F$, $F=1-2m/r$. Its boundary times are $\pm T_R(r)$ with

$$
T_R(r)=R-r+2m\log\frac{R-2m}{r-2m}.
$$

The test ray at $r=3m$ has $d\phi/dt=1/(3\sqrt3\thinspace m)$. It crosses the diamond in $2T_R(3m)$ and can wind arbitrarily many times as $R/m$ grows. The domain $D _ \gamma$ from [the product calculation](product.md) is exactly the region $3m\le r\le R$, $|t|\le T_R(r)$. As a positive integration element $w\thinspace du\thinspace dv=2\thinspace dt\thinspace dr$ here. Thus

$$
\Psi=2\int _ {3m}^R T_R(r)\frac{6m-r}{r^3}\thinspace dr .
$$

A primitive of $(6m-r)/r^3$ is $B(r)=(r-3m)/r^2$. It vanishes at the orbit. Integration by parts, including the weight $T_R$, gives

$$
\boxed{\Psi=2\int _ {3m}^R\frac{B}{F}\thinspace dr
=2\log\frac R{3m}-\log\frac{F(R)}{F(3m)}.}
$$

In contrast the integral of the positive part is

$$
\boxed{\Psi _ +=\frac{T_R(6m)}{6m}+2\log 2-\log\frac{F(6m)}{F(3m)}
=\frac{T_R(6m)}{6m}+\log 2.}
$$

It grows linearly to leading order in $R/m$, while $\Psi$ grows logarithmically. The positive part here is taken on the **actual domain**. Enlarging it to a rectangle cannot fix this loss. Both boundary factors $L _ \pm$ in (1) of the product calculation grow as constant multiples of $(R/m)^2$ for a fixed body, since $ds/dr=1$ in the exterior in unit Killing normalization. So the version retaining only positive curvature fails even with any fixed logarithmic allowance in $1/(qq')$.

The signed formula has a direct independent check. Let $s_0$ be the affine distance from the center to $3m$ in the same normalization and $s_R=s_0+R-3m$. The endpoint directions are tangential, so $z _ -z _ +=(R/(3m))^2(s_0/(3m))^2/F(3m)$. Substitution into the product identity uses $C _ {\ast}=(s_R/R)^2/F(R)$ and gives exactly that expression.

## 3. This is not just an isolated exceptional trajectory

For each finite $R$ the ray meets both boundaries transversely. The geodesic flow, crossing times and the integrals over $D _ \gamma$ depend continuously on nearby entry data. For example, restrict nearby rays to have $r$ within a fixed small distance of $3m$ throughout their flight, using the open vacuum neighborhood of this orbit. For each sufficiently large $R$ there is an open set of positive strip area with $\Psi _ +>R/(12m)$, $|\Psi-\Psi _ {\rm orbit}|<1$ and endpoint radii in $(5m/2,7m/2)$. The size of this set may shrink rapidly with $R$. Its existence rules out discarding the loss as a measure-zero defect in a uniform pointwise test.

There is a stronger measure estimate in the exterior tube. Suppose the ray remains in $|r-3m|\le m/4$ for a full azimuthal interval of length $\Phi$ within the vacuum region. Set $X=1/r$, $h=3m X-1$. The [orbital equation](turns.md) gives $h''=h+h^2$. Here $|h|\le1/11$. Thus $h''=(1+h)h$ with $1+h\ge10/11$. With $\kappa=\sqrt{10/11}$, comparison with the sum of two exponentials yields

$$
|h(\phi)|\le\frac1{11}(e^{-\kappa\phi}+e^{-\kappa(\Phi-\phi)})\quad(0\le\phi\le\Phi).
$$

Indeed the comparison function has nonpositive image under $\partial _ \phi^2-(1+h)$ and dominates both signs at the ends. For $\Phi\ge2$ the mean value theorem on the central interval of length two followed by integration of $h''$ gives $|h'(\Phi/2)|\le C e^{-\kappa\Phi/2}$ with a universal constant. The Schwarzschild first integral is

$$
\frac{9m^2}{b^2}=(h')^2+\frac13-h^2-\frac23 h^3 .
$$

Consequently $|9m^2/b^2-1/3|\le C_1 e^{-\kappa\Phi}$, giving $|b/(3\sqrt3 m)-1|\le C_2e^{-\kappa\Phi}$ for sufficiently large $\Phi$. The exact rate in the linearization is one. The displayed rate is a uniform lower bound on the exponent throughout the tube.

For rays staying in the tube all the way from entry to exit we can convert this to a strip-area bound without a square-root loss at the tangency. Write $x=r _ -/m$, $p=\cos\alpha$ and $D(x)=(x-2)/x^3$. Then $m^2/b^2=D(x)/(1-p^2)$, and $D(3)-D(x)=(x-3)^2(x+6)/(27x^3)$. The condition on $b$ implies

$$
\left|p^2-(x-3)^2\frac{x+6}{x^3}\right|\le C_3e^{-\kappa\Phi}.
$$

Use $v=(x-3)\sqrt{(x+6)/x^3}$, whose derivative is bounded above and away from zero on $[11/4,13/4]$. The region $|(p-v)(p+v)|\le\varepsilon$ in a bounded rectangle has area $O(\varepsilon(1+|\log\varepsilon|))$ by integrating in one of the two linear coordinates. For large $\Phi$ the allowed $p$ stay in $[-1/2,1/2]$. The strip Jacobian is

$$
|d\tau _ {\rm strip}\thinspace dz _ -|=\frac{dx\thinspace dp}{x\sqrt F(1+p)\sqrt{1-p^2}},
$$

uniformly bounded there. Thus the area of the entire-flight tube family is $O((1+\Phi)e^{-\kappa\Phi})$ with universal constants. Each ray has $z _ -\ge c R/m$ for some universal $c>0$ because $g\ge F$. Its contribution to $\mathcal I$ is $O((m/R)^3(1+\Phi)e^{-\kappa\Phi})$. This argument covers the stated tube family only. Rays visiting the tube after traveling elsewhere would need a separate entry-to-tube analysis.

[Algebra and numerical checks](propagation_check.py) · [record](propagation_checks.txt)
