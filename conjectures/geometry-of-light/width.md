# An integral test and a regular-tip countertest

A uniform power law on every subinterval is unnecessary for the [spherical boundary test](cone-test.md). This gives a criterion which only uses the profile of a single light cone and a positive lower bound on compactness complement $F$ throughout the diamond. All estimates below are working derivations.

## One boundary functional

Normalize $R=1$. Let $v(a)$ be the affine parameter from the tip to radius $a$ on the lower cone and $V=v(1)$. Define

$$
W(q)=q+\frac{q^3}{v(q)}\int_q^1\frac{dv(a)}{a^2}
=\frac{q^3}{v(q)}\left(V+2\int_q^1\frac{v(a)}{a^3}\thinspace da\right),
\qquad \mathcal B=\int_0^1 W(q)^2\thinspace dq.
$$

The two forms agree by integration by parts. This $W$ is a function of entry radius only, distinct from the full two-end cost in 04. It is independent of constant affine rescaling. Denote the corresponding upper-cone functional by $\mathcal B _ +$ and the lower one by $\mathcal B _ -$.

> **Proposed estimate.** If $F\ge\delta>0$ throughout a regular centered spherical diamond as in the boundary test, then
>
> $$
> \mathcal I\le\frac{4\pi^2}{\delta}\left(\frac1\delta+\frac{\min(\mathcal B _ -,\mathcal B _ +)}{\epsilon^2}\right)
> $$
>
> for some $\epsilon$ depending only on $\delta$.

Use the notation $H,Y,J,C,d,b$ and the bootstrap in [the boundary test](cone-test.md#use-affine-width-instead-of-radius-loss). For $v_0=v(q)$ put $D(v)=\int _ {v_0}^v dt/a(t)^2$. Then $v/a(v)^2\le v_0/q^2+D(v)$. The estimates before the power-law substitution give

$$
H\le32Y_0^2D,\qquad J\le16Y_0^2 D^2,\qquad
vH/a^2\le32z^2W(q)^2,\qquad vb\le2zW(q).
$$

For instance $J$ is bounded by $32Y_0^2\int D\thinspace dD$. Because $d\le2CvH/a^2$, choose $\epsilon>0$ so $64C\epsilon^2<1/2$, $16\epsilon^2<1/4$ and $8C\epsilon<\sqrt\delta$. If $z W(q)\le\epsilon$, continuation gives positive outward radial velocity at exit and $z'\ge\sqrt\delta$.
At each $q$ split the integral over $z$ at $\epsilon/W(q)$. Bound the integrand on the lower interval by $(z+\sqrt\delta)^{-3}$ and on the upper by $z^{-3}$. The sum of the two integrals is at most $1/(2\delta)+W(q)^2/(2\epsilon^2)$. Use $|d\tau|=dq/g\le dq/\delta$ and multiply by $8\pi^2$. Time reversal gives the estimate with the better of the two cones.

## What the endpoint really measures

For a power profile $v(a)=V a^\gamma$ with $\gamma>2$, one gets

$$
W(q)=\frac{\gamma q^{3-\gamma}-2q}{\gamma-2}.
$$

Its squared integral diverges at $\gamma=7/2$ logarithmically and above it by a power. This is a statement about a sufficient criterion, not the ray integral itself. If $v(a)/V=a^{7/2}(1+\log(1/a))^\beta$ on the small-radius tail, the parentheses in the second formula for $W$ tend to a positive finite limit. Thus the endpoint passes precisely for $\beta>1/2$. Power profiles at a singular tip are comparison functions. A regular cone has a linear affine law at sufficiently small radius for each individual experiment. Uniformity of the onset scale matters.

## A regular past alone does not control this integral

Use ingoing Vaidya null dust as a comparison spacetime, with advanced time $t$, mass $m(t)$, $F=1-2m(t)/r$ and metric $-Fdt^2+2dt\thinspace dr+r^2d\omega^2$. See [the self-similar background of Nolan, §2](https://arxiv.org/pdf/gr-qc/0608040#page=5) for the linear-mass model. The construction below changes its onset. Fix $0<k<1/4$, $\lambda=k(1-2k)/2$, and choose $T>1$. Take $m(t)=\lambda t$ on $[1,T]$. On $[1-\eta,1]$ with $\eta=k^2/2$, multiply $\lambda t$ by a smooth nondecreasing cutoff flat at both ends, zero on the left and one on the right. Set $m=0$ earlier. After $T$ one may taper $m'$ smoothly from $\lambda$ to zero, keeping $0\le m'\le\lambda$ and finite total mass.

Follow $r=kt$ on $[1,T]$ backwards using $dr/dt=F/2$. On the transition, $r\ge k-\eta/2$ because $dr/dt\le1/2$ for $m\ge0$. Hence

$$
F\ge1-\frac{k(1-2k)}{k-\eta/2}\ge k.
$$

At $1-\eta$ the ray is therefore at positive radius. Continue backwards through flat space to an ordinary center at time $1-\eta-2r(1-\eta)$. This produces a regular **past** vertex. To the future of $T$, comparison with the continued line $kt$ gives $r(t)\ge kt$ since $m(t)\le\lambda t$. Thus this particular radial light ray can escape.

Along the cone the mixed stress $T _ {uv}$ vanishes for pure radial dust. The identity in [dynamic.md](dynamic.md) yields $g=F$ from the regular tip. On the long interval, $g=2k$, so $v(q)/V=q^{1/(2k)}$ exactly for $1/T\le q\le1$, taking the final sphere $r=kT$ as the normalized waist. In particular for $k=1/10$ we have

$$
\mathcal B _ -\ge\int _ {1/T}^1 q^{-4}\thinspace dq=(T^3-1)/3,
$$

using just the $V$ term in $W$. At $k=1/7$ the analogous lower bound is $\log T$. Both examples have a uniform positive $F$ on the ray, positive expansion, a regular past vertex and finite final mass for each $T$.

**Limitation.** The infalling null dust collapses at the center. It has singular angular support and does not supply a smooth Vlasov history, a regular future tip, or a full admissible diamond. The final sphere used here is only a cut. An individual escaping ray does not enforce regularity of the interior. The calculation rules out controlling $\mathcal B _ -$ by a regular past and a one-sided gap on that cone alone. It does not disprove 03 or 04, nor even the minimum-of-two-cones criterion.
