# Dynamical spherical diamonds · from redshift to phase volume

This note concerns centered diamonds in the smooth polar class of [03](../03-gravity.md). We give a conditional first-turn test for [04](04-rays.md). The [proposed gap proof](gap.md) controls the width of the strip. A [second route](width.md) uses the affine profile on a single cone. No general ray estimate is claimed.

## The cone cannot stall at fixed compactness

On either cone use coordinates oriented outward from its tip, reversing time for the upper cone. Put $u=0$ on it, $v=s$ affine, $w=1$ there, with metric $-w\thinspace du\thinspace dv+r^2d\omega^2$. The mixed field equation gives

$$
\partial_v(-4rr_u)=1-16\pi r^2 T _ {uv}\le1.
$$

At the regular tip $rr_u=0$. Since $r_v>0$, it follows that

$$
F=-4r_u r_v\le sr_v/r=g\le1.
$$

The upper bound is null concavity. The exact formula is $F/g=1-(16\pi/s)\int_0^s r^2 T _ {uv}\thinspace dv$. In particular if $F\ge\delta>0$ then each strip in [the overlap calculation](scattering.md) has width $T\le\delta^{-1}$. At an endpoint let $\alpha$ be the local angle from the generator oriented to the future. Then

$$
z=\frac Rr\thinspace\frac{g}{\sqrt F}\tan(\alpha/2)
\ \ge\ \sqrt{\delta}\thinspace\frac Rr\tan(\alpha/2).
$$

At exit use $z'$ instead of $z$. This rules out the previously observed single-shell width divergence under a uniform gap.

## Exactly how much redshift is dangerous?

Use future directed affine momentum along a crossing ray. Let $E$ be its energy measured by the polar observer, $v$ the outward radial direction cosine, $L=r E\sqrt{1-v^2}$ its angular momentum, $R$ the waist radius, and $r_0$ the entry radius. Set $q=r_0/R\in(0,1]$. For rays with $v _ {\rm in}>0$ and $v _ {\rm out}<0$ let $r_b$ be the radius at the **first** radial turn. At that turn $E_b=L/r_b$, hence

$$
\frac{E _ {\rm in}}{E_b}=\frac{r_b}{r_0\sin\alpha _ {\rm in}}.
$$

If $z,z'<h<\sqrt\delta$, both signs hold and $\sin\alpha _ {\rm in}<2hq/\sqrt\delta$. In particular

$$
\frac{E _ {\rm in}}{E_b}>\frac{\sqrt\delta}{2h q}\frac{r_b}{r_0}.
$$

This is an exact necessary condition. A small entry angle requires a **large** energy loss relative to the growth of radius before the first turn.

Suppose uniformly on these first outward segments that

$$
E _ {\rm in}/E_b\le K(r_b/r_0)^p,\qquad K\ge1 .
$$

For $p\le2$, use $1\le r_b/r_0\le1/q$. No simultaneous low costs are possible for $h<h _ {\ast}=\sqrt\delta/(2K)$. For $p>2$ both costs below $h<h _ {\ast}$ require $q<(h/h _ {\ast})^{1/(p-2)}$. The strip width restricted to those entry radii is at most $\delta^{-1}(h/h _ {\ast})^{1/(p-2)}$. Thus

$$
M(h)\le\delta^{-1}h(h/h _ {\ast})^{1/(p-2)}\qquad(0<h<h _ {\ast},\ p>2).
$$

Above $h _ {\ast}$ use $M(h)\le h/\delta$. Integrating the overlap bound gives the following.

> **Sufficient criterion.** A uniform redshift estimate as above with any $p<5/2$ implies a uniform bound for centered spherical diamonds. For $p\le2$ the bound is $12\pi^2/(\delta h _ {\ast}^2)$. For $2<p<5/2$ it is
>
> $$
> \frac{24\pi^2}{\delta h _ {\ast}^2}
> \left(\frac12+\frac{1}{1/(p-2)-2}\right).
> $$

The threshold $5/2$ is a feature of this sufficient test. It is not asserted to be optimal. Only the energy change up to the first turn enters. A variant stops at the first $v=1/2$, replacing the factor one at the turn in $L/(r_b E_b)$ by $\sqrt3/2$ and decreasing $h _ {\ast}$ accordingly. This avoids a nearly stationary segment.

## Why a radial redshift estimate cannot simply be copied

The [boundary-cone argument](cone-test.md) avoids this substitution. For the polar equations used below see [Gundlach, equations (7)–(11)](https://arxiv.org/pdf/1610.08908#page=2).

Along the first outward segment use $\ell=\log(r/r_0)$, $D=4\pi r^2\rho$, $P=4\pi r^2p_r$, $J=4\pi r^2j$ with positive outward flux $j$, and $x=m/r$. Write the metric $-e^{2\mu}dt^2+e^{2\lambda}dr^2+r^2d\omega^2$ with $e^{-2\lambda}=F$. The polar equations are $\mu_r=(x+P)/(rF)$, $\lambda_t=-e^{\mu+\lambda}J/r$, $m_r=D$ and $m_t=-e^{\mu-\lambda}J$. The geodesic relation $d\log E/dt=-\lambda_t v^2-e^{\mu-\lambda}\mu_r v$ then gives

$$
-\frac{d\log E}{d\ell}=\frac{x+P-Jv}{F},\qquad
\frac{d x}{d\ell}=D-J/v-x .
$$

For radial $v=1$, $P\le D$ gives $-d\log E/d\ell\le (2x+dx/d\ell)/F$. For nonradial $v<1$ the residual is $P-D+J(1/v-v)$, which can be positive for a nearly radial outward stream. Substituting the radial inequality on the test ray would therefore be unjustified. Even on a radial ray, $F\ge10^{-12}$ alone would give a poor exponent. Angular transport and the dynamics of the matter still matter.

In a static spherical lens the redshift is $N(r_b)/N(r_0)$. The optical-radius estimate in [static.md](static.md) gives $p=1$ and $K=(2/\sqrt3)^3$. In the ideal optical cylinder $N\propto r$, giving $p=1$ exactly between radii. These examples do not control the dynamical case.
