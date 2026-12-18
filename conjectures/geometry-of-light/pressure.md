# What actually accumulates along a ray?

The [transverse moment estimate](moments.md) uses the identity in the last section with a larger power of radius. It gives the opposite monotonicity under an explicit compactness assumption. The [coupled proof](coupled.md) adds a weight and a boundary term.

**Working reduction for Question 04.** This test uses the full radial profile of the transverse pressure and compactness on the boundary. It is an exact reformulation of the affine-stretch condition in [cone-test.md](cone-test.md), with a quantitative improvement over a pointwise compactness cutoff. It does not assume stationarity.

Choose the outgoing time orientation on either cone, let $v$ be affine distance from the regular vertex, and choose $w=1$ there as in [dynamic.md](dynamic.md). Keep $F=1-\chi\ge\delta>0$, $g=vr_v/r$, and define

$$
P _ \perp=8\pi r^2p_T=16\pi r^2T _ {uv}/w,
\qquad A= -4rr_u.
$$

Here $p_T$ is one of the two equal tangential pressures. The displayed identity uses the vanishing stress trace. From the mixed field equation,

$$
A'=1-P _ \perp,\qquad A=rF/r_v,\qquad A/v=F/g\in[\delta,1].
$$

Primes in this display mean $d/dv$. Hence the exact stretch exponent between cuts of radii $q\le a$ satisfies

$$
\boxed{\displaystyle
\log\frac{v(a)}{v(q)}
=\int_q^a\frac{1-P _ \perp}{F}\thinspace\frac{dr}{r}
+\left[\log\frac gF\right] _ q^a .}
$$

The endpoint correction has absolute value at most $\log(1/\delta)$. This also follows by integrating $d\log A/d\log r=(1-P _ \perp)/F$. No replacement of $P _ \perp$ by an average on a spacelike slice is allowed.

### The geometric content is the angular Weyl curvature

Use the curvature convention in which the orthonormal angular sectional curvature of a Schwarzschild sphere is $2m/r^3$. For the angular plane of a symmetry sphere put $\mathcal E=C _ {\hat\theta\hat\phi\hat\theta\hat\phi}$, with $C$ the Weyl tensor. The warped-product curvature formula and vanishing scalar curvature give

$$
R _ {\hat\theta\hat\phi\hat\theta\hat\phi}=\frac{1-|\nabla r|^2}{r^2}=\frac{\chi}{r^2},
\qquad
\mathcal E=\frac{\chi}{r^2}-\frac12(R _ {\hat\theta\hat\theta}+R _ {\hat\phi\hat\phi})
=\frac{\chi-P _ \perp}{r^2}.
$$

This uses only the angular components of Einstein's equation and the trace-free matter condition. The relation between spherical mass, pressure anisotropy and Weyl curvature has a long history, for example [Herrera et al.](https://arxiv.org/abs/gr-qc/0102058). The application here is to the affine cost in 04. The exact transport identity is

$$
\frac{d}{d\log r}\log\left(\frac{v F}{r g}\right)=\frac{r^2\mathcal E}{F}.
$$

It is useful to keep the endpoint terms in the equivalent integrated form

$$
\frac{v(a)}{v(q)}
=\frac aq\thinspace\frac{(g/F)(a)}{(g/F)(q)}
\exp\left(\int_q^a\frac{r^2\mathcal E}{F}\frac{dr}{r}\right).
$$

In a trace-free spherical patch with $\mathcal E=0$ on just one cone and uniform $F\ge\delta$, this implies $v(a)/v(q)\le a/(\delta q)$. It allows arbitrarily sharp gradients of matter. In a Schwarzschild vacuum interval $\mathcal E=2m/r^3$, so the integral is $\log(F(a)/F(q))$, consistent with constant $dr/dv$ there. The nonzero scalar curvature of the [conformal counterexample](conformal.md) is essential to distinguishing it from this calculation.

More generally, suppose on one cone the signed integral of $r^2\mathcal E/F$ over each interval is at most $D+\beta\log(a/q)$ for a common $\beta<5/2$ and $D\ge0$. Then the affine test holds with any $\gamma\in(2,7/2)$ satisfying $\gamma\ge1+\beta$ and $K=e^D/\delta$. This version uses only measured radial geometry and a component of curvature. No scalar curvature component by itself is claimed to control the general nonspherical problem.

### A sufficient condition allowing arbitrarily many layers

Suppose on one cone that for some fixed $2<\gamma<7/2$ and $D\ge0$,

$$
\sup _ {0<q<a\le1}\int_q^a
\frac{\gamma\chi-(\gamma-1)-P _ \perp}{1-\chi}\thinspace\frac{dr}{r}\le D .
$$

This is exactly the boundary power test up to the bounded endpoint term. Take $K=e^D/\delta$ in [the proof](cone-test.md). In particular it suffices that $P _ \perp\ge[\gamma\chi-(\gamma-1)] _ +$ pointwise on one cone. Local violations are allowed as long as the largest accumulated excess over an interval remains bounded. No pointwise upper bound on particle density is needed.

For example at $\gamma=10/3$ a layer with $\chi=4/5$ needs $P _ \perp\ge1/3$ to have nonpositive excess, whereas radial null dust there has excess $5/3$ per unit logarithmic radius. A vacuum-like layer with $\chi\le1/2$ has excess at most $-4/3$. Thus repeating a high layer of logarithmic thickness $b$ and a low one of thickness $5b/4$ cannot increase the maximum excursion beyond $5b/3$ when $\chi\le4/5$ and $\chi\le1/2$ respectively, even with zero pressure throughout. This is a test of input profiles. The construction of matter actually realizing any such profile is a different problem.

### A necessary test for failure

A sequence of diamonds with $\mathcal I\to\infty$ and common $\delta$ must have diverging maximum excess on **both** cones, for every fixed $2<\gamma<7/2$. Otherwise there is a subsequence with a uniform one-cone bound. Neither finding a single interval of positive excess nor finding one cone with unbounded excess suffices. The [regular-tip countertest](width.md) has $P _ \perp=0$ and reproduces its exponent $1/F$ exactly.

### A geometric identity away from the cone

In a general smooth patch the mixed logarithmic derivative of the product $w r^4$ is free of explicit stress components:

$$
(\log(wr^4)) _ {uv}=\frac{w}{2r^2}(3F-1).
$$

Indeed the $-16\pi T _ {uv}$ term from $\log w$ cancels $16\pi T _ {uv}$ from $4\log r$. The remaining expression uses $4r_u r_v=-Fw$. Integrating on a characteristic rectangle gives a signed corner ratio, invariant under separate reparametrizations of the two null coordinates. The sign changes at $\chi=2/3$. This scalar relation alone is not a photon-orbit criterion.

One way to test its strength is to integrate it over the entire interior of the cone. Set

$$
L_p(v)=\int_0^{u_c(v)} r^p w\thinspace du,\qquad p>1
$$

with $u_c(v)$ the center. Differentiating at fixed $u$ and using regularity, $w(0,v)=1$ and $a=r(0,v)$, yields

$$
L_p'=4\frac{a'}aL_p
+(p-4)\int r^{p-1}r_v w\thinspace du
+\int_0^{u_c}\frac{w(3F-1)}{2r^2}
      \left(\int_u^{u_c}r^p w\thinspace d\tilde u\right)du .
$$

The endpoint term vanishes and the swapped integral is locally integrable at the center. In the inner integral use $X=-r_u/w$ increasing in $u$ to bound it by $r^{p+1}/((p+1)X)$. For $p=3$ the negative-sign part of the last integral is nonpositive, and on its positive-sign part the resulting total coefficient of $r^{p-1}w/(4X)$ is $-F+(3F-1)/2=(F-1)/2\le0$. Therefore

$$
(L_3/a^4)'\le0.
$$

This useful sign has the wrong orientation for an upper bound on affine stretch. Indeed $X\ge X(0,v)\ge\delta v/(4a)$ gives $L_3/a^4\le a/(\delta v)$, and comparing the region $a/2\le r\le a$ using [the transverse estimate](cone-test.md) gives a lower bound by a positive multiple of $a/v$. Decay of $L_3/a^4$ therefore permits rapid growth of $v/a$. Care is needed before using the stress-free curvature identity as a proof of the desired upper bound.
