# Counting the first turn of a light ray

**Working reduction, 18 December 2026.** A centered spherical experiment with a uniform compactness gap has a possible divergence only from rays which reverse radial direction. We can count these rays *at the first reversal*. The counting density is the positive part of the radial derivative of $N/r$, where $N$ is the lapse. This gives a test in terms of the time and radius of a turn. A second test permits a moving threshold in place of a literal turn.

Use the regular polar chart of [the angular calculation](angular.md) with lapse $N$, $E=N/\sqrt F$, $s=EF$, $F=1-2M/r$. The mass and stress variables are $M,D,J,P$ of [the momentum equation](flux.md), with $P$ radial. The diamond has a central past and future vertex, a common waist radius $R$ and $\delta\le F\le1$. Let $\mathcal Q$ denote its open $(t,r)$ quotient at $r>0$.

## 1. An individual ray does not need to be part of the matter

Fix angular momentum $L>0$. Use the increasing azimuth $\phi$ in the orbital plane, affine parameter $\xi$ and polar direction cosine $u$. Put

$$
y=\frac rL\frac{dr}{d\xi}=\frac{d\log r}{d\phi}
 =\frac{\sqrt F\thinspace u}{\sqrt{1-u^2}},\qquad B=\sqrt{F+y^2}.
$$

In the clock of [the angular calculation](angular.md), $d\tau=B\thinspace d\phi$. The two equations there give

$$
\frac{dy}{d\phi}=y^2+\frac{3F-1}{2}-\Pi_y,\qquad
\Pi_y=\frac{P B^2-2JyB+Dy^2}{F}
=\frac1F\int (Bz-y)^2\thinspace d\eta(z)\ge0. \tag{1}
$$

The terms linear in the flux add to the cross term of this square. Equivalently, $X=1/r$ satisfies $X''=((1-3F)/2+\Pi_y)X$. In Schwarzschild vacuum this gives $X''+X=3M X^2$. Related evolution equations are known. In particular [Cao and Song, Eq. (4.12)](https://arxiv.org/pdf/1910.13758#page=8) give the corresponding mass and normal pressure terms for a photon surface in its proper time. With projected proper time $d\sigma=r\thinspace d\phi$, the derivative $d^2\log r/d\sigma^2=(y'-y^2)/r^2$ gives the same combination. We derive (1) directly for each ray and use no existence assumption on a photon surface.

Here is a short consequence that does not require confinement of **any** of the surrounding gas. If $0<F\le1/12$ and $149/100\le c=(1-u)/(F(1+u))\le151/100$ on a connected ray segment, then

$$
\Delta\phi<3/10,\qquad 0\le\log(r _ {\rm end}/r _ {\rm start})<123/1000.
$$

Indeed $y=(1-cF)/(2\sqrt c)$ lies strictly between $7/20$ and $41/100$. Thus $y'\le (41/100)^2-3/8<-1/5$. Integrate this and then $d\log r=y\thinspace d\phi$. The bound also gives $\Delta\tau<4/25$ since $B^2\le1/12+(41/100)^2$. It concerns one continuous stay. At a different time the ray may return.

## 2. A two-dimensional count

Use $z _ -,z _ +$ for the two costs divided by $L$, called $z,z'$ in [the strip formula](scattering.md). In this section $z _ \pm$ are costs, distinct from the integration variable in (1). At each endpoint let $g$ denote its own cone's affine expansion factor. Then

$$
z _ -=\left.\frac Rr\frac{g}{B+y}\right| _ {\rm entry},\qquad
z _ +=\left.\frac Rr\frac{g}{B-y}\right| _ {\rm exit}. \tag{2}
$$

In fact $(B+y)(B-y)=F$ and the half-angle formulas give (2). Since $g\ge F\ge\delta$ and $r\le R$, simultaneous costs below $h\le\sqrt\delta$ imply $y _ {\rm entry}>0$ and $y _ {\rm exit}<0$.

Through a point $(t,r)$ launch the ray with $y=0$ and trace it in both directions. Rotations and affine scaling make its reduced history unique. Let $\mathcal T$ consist of such points where $y'<0$ and $y$ was strictly positive from entry until this event. Denote the endpoint costs of that ray by $z _ \pm(t,r)$. Then for $0<h\le\sqrt\delta$ the strip overlap is

$$
\boxed{\displaystyle
M(h)=\int _ {\mathcal T\cap\lbrace z _ -<h,\ z _ +<h\rbrace }
  \left[\partial_r\left(\frac Nr\right)\right] _ +\thinspace dt\thinspace dr .} \tag{3}
$$

Counting all downward turns without the first-turn restriction would in general overcount. The notation $[a] _ +$ means $\max(a,0)$.

**Jacobian.** Reduce by rotations and fix $L$. The radial momentum one-form divided by $L$ is

$$
\theta=\frac{p_t\thinspace dt+p_r\thinspace dr}{L}
=-\frac{EB}{r}\thinspace dt+\frac y{rF}\thinspace dr .
$$

The reduced Hamiltonian on its zero shell is obtained from the null Hamiltonian by replacing the angular term by $L^2/(2r^2)$. The derivative $d\theta$ annihilates the characteristic vector field on that shell. Its pullbacks to sections along the same trajectories therefore agree, also for a variable travel time. On entry its absolute area form is $|d\tau _ {\rm strip}\thinspace dz _ -|$ by [the strip normalization](scattering.md). At $y=0$, $\theta=-(N/r)\thinspace dt$, so the signed coefficient of $dt\wedge dr$ is

$$
\partial_r(N/r)=\frac{E}{r^2\sqrt F}\left(\frac{1-3F}{2}+P\right).
$$

It is positive precisely for a downward transverse turn by (1). This proves the determinant with no factor for the exit, no angular multiplicity and no extra power of $F$.

**Exceptional turns.** The map from the $y=0$ section to entry is smooth locally, since an interior ray of nonzero angular momentum meets a radial cone transversely and cannot hit the regular center. At a degenerate turn the computed Jacobian vanishes. The critical values have area zero by Sard's theorem on a countable exhaustion. Remove all such rays. Every remaining low-cost ray has a first zero of $y$ and it is a downward crossing. The restriction to $\mathcal T$ gives one preimage. The change of variables now proves (3). This also handles rays with an earlier tangency followed by a later crossing, since their entry data were removed.

**Exact test.** Put $h_0=\sqrt\delta$. By the [phase volume formula](scattering.md),

$$
0\le\frac{\mathcal I}{8\pi^2}-
 \int _ {\mathcal T\cap\lbrace \max(z _ -,z _ +)<h_0\rbrace }
 \frac{[\partial_r(N/r)] _ +}{(z _ -+z _ +)^3}\thinspace dt\thinspace dr
\le\frac{7}{8\delta h_0^2}. \tag{4}
$$

Indeed on $z _ -\ge h_0$ integration of $z _ -^{-3}$ gives $1/(2\delta h_0^2)$, using strip width at most $1/\delta$. On $z _ -<h_0\le z _ +$, integration of $(z _ -+h_0)^{-3}$ gives $3/(8\delta h_0^2)$. The two regions are disjoint. Their bounds sum to the displayed constant.

## 3. Move the section with the metric

Choose any smooth function $k(t,r)>1$ in the experiment, finite up to each open cone, and put $a=\sqrt{k^2-1}$. The new section is $y=\sqrt F\thinspace a$, or $u=a/k$. Its area coefficient is

$$
\mathcal J_k=\frac1r\partial_t\left(\frac{a}{\sqrt F}\right)
                +\partial_r\left(\frac{Nk}{r}\right). \tag{5}
$$

This follows by substituting the section in $\theta$ before differentiating. To check its sign, along the reduced flow in $t$, write $Y=\sqrt F\thinspace a$. The coefficient equals $(Y_t+(dr/dt)Y_r-dy/dt)/(rF)$ on the section. Indeed the full two-form contains $dy\wedge dr/(rF)$ and annihilates that flow. Thus downward crossings of $y-Y$ have positive density. The same Sard argument applies.

Suppose $k+a\le H$ along **entry**, uniformly. If $z _ -<\sqrt\delta/H$, the ray starts above this section by (2). If $z _ +<\sqrt\delta/H$, the ray finishes below it. Consequently (3) and (4) apply with $h_0=\sqrt\delta/H$, the new first downward section and density $[\mathcal J_k] _ +$. In particular

$$
\mathcal J_k\le0\quad\Longrightarrow\quad
\mathcal I\le 7\pi^2 H^2/\delta^2 . \tag{6}
$$

More generally a family of sections, one for each $0<h<h_0$, suffices. If each has the same entry bound and $\int _ {\mathcal Q}[\mathcal J _ {k_h}] _ +\thinspace dt\thinspace dr\le A(h)$, then $M(h)\le A(h)$. It suffices to have $\int_0^{h_0} A(h)\thinspace dh/h^4$ uniformly bounded. One can restrict the integral to any known superset of the relevant first crossings. The bound over the full quotient can be wasteful because most downward crossings need not be cheap.

## 4. One explicit dynamical consequence

Let $x=M/r$, $Z=(x+P)/F$, and

$$
K=(2-3x+P)/\sqrt F=\sqrt F(Z+2),\quad k=K^3/4,\quad a=\sqrt{k^2-1}.
$$

The algebraic inequality $(2-3x)^2-3F=(1-3x)^2$ and $P\ge0$ give $K\ge\sqrt3$, so $k>1$. The [radial momentum equation](duration.md) for trace-free matter implies

$$
rP_r=D-P-(D+P)Z-\frac rE\partial_t(J/F),
\qquad
rK_r=-\sqrt F Z(Z-1)-2P/\sqrt F-\frac rN\partial_t(J/F).
$$

The first expression uses $r E_r/E=(D+P)/F$. The second uses $r x_r=D-x$. Thus (5) becomes

$$
r\mathcal J_k =
\partial_t(a/\sqrt F) -\frac{3K^2}{4}\partial_t(J/F)
-\frac{Nk}{r}\left(\frac{2(Z-1)^2}{Z+2}+\frac{6P}{F(Z+2)}\right). \tag{7}
$$

If $K\le K_0$ on entry and the sum of the first two terms is at most the nonnegative expression subtracted on the right throughout, (6) holds with $H=K_0^3/2$. No upper bound on time derivatives separate from this one-sided combination is required.

In the static case the two time derivatives vanish. The [static argument](static.md) gives $K\le2$, recovering a uniform bound even though the constant in (6) is loose. In flat space $K=2$, $k=2$ and $\mathcal J_k=-2/r^2$. On the exact optical cylinder $K=\sqrt3$ and $\mathcal J_k=0$. A time-dependent metric with $F$ bounded below need not satisfy the new sign just from the polar constraints.

The question left by (7) is whether a different choice of moving section, possibly determined by a radial integral, can absorb the remaining time derivatives for a general dispersing solution. A negative answer for one choice would invalidate only that sufficient test. The change of variables in (3) and (4) still applies.

[Verification script](flux_check.py) · [record](flux_checks.txt)
