# A boundary test for the dynamical ray inequality

For the stronger sufficient cutoff $55/63$ see [the transverse moment argument](moments.md), which supplies the affine stretch hypothesis used below. The [coupled estimate](coupled.md) further improves the cutoff to $8/9$ inclusively.

**Working result.** For a centered dynamical spherical diamond it suffices to bound affine stretching on just **one** of the two boundary cones, together with a lower bound on $F$ throughout the diamond. In particular the phase-volume bound of [04](04-rays.md) holds, subject to verification of the proof below, whenever $2m/r\le c<5/7$ throughout a centered diamond with regular center and the untrapped polar chart. The bound can depend on $c$. Time dependence, rapid oscillations and large derivatives are allowed.

## Assumptions and notation

Take the spherical Einstein–massless Vlasov equations in the conventions of [the local identities](diamond.md). Use both time orientations as needed. Write $0<\delta\le F\le1$ throughout the diamond. Normalize the waist radius to 1. Use $u=0$ on the lower cone with $v$ affine there and $v=0$ at its tip. The upper cone has $v=V$. Normalize $w(0,v)=1$. Write $a(v)=r(0,v)$, $a(V)=1$. From [the cone identity](dynamic.md),

$$
\delta\le F(0,v)\le va'(v)/a(v)\le1,\qquad
-r_u(0,v)\le v/(4a(v)).
$$

Use the hypothesis

$$
\frac{v}{v_0}\le K \left(\frac{a(v)}{a(v_0)}\right)^\gamma\qquad(0<v_0\le v\le V),\quad K\ge1,\quad 2<\gamma<7/2 .
$$

If an exponent at most 2 works, increase it slightly. In particular $F\ge1-c>2/7$ gives this with $K=1$ by integration, picking $\gamma\ge1/(1-c)$ strictly below $7/2$. A smaller $\delta$ is allowed when the integrated hypothesis is checked separately.

## Following a ray near the cone

Fix an entry parameter $v_0$, set $q=a(v_0)$, and let $s(v)$ denote the $u$ coordinate of the test ray with $s(v_0)=0$. For its affine momentum $p$ and angular momentum $L>0$ put $b=-p_v/L>0$. We have $b_0=b(v_0)=zq/v_0$ by the definition of entry cost $z$. The null Hamiltonian

$$
-2p_u p_v/w+L^2/(2r^2)=0
$$

gives

$$
s'=\frac{4r^2b^2}{w},\qquad
\frac{d\log b}{dv}=\partial_v\log w-\frac{2r_v}{r}
$$

evaluated on the ray. The derivative on the right is a partial derivative. This distinction keeps the incoming radiation terms under control.

## A transverse estimate with no derivative bound on the matter

Write $X=-r_u/w$, and fix $v$ temporarily. Focusing and the mixed equation give

$$
\partial_u\log X=\frac{4\pi r T _ {uu}}{-r_u}\le\frac{2(-m_u)}{rF},\qquad
-m_u=\frac{8\pi r^2}{w}((-r_u)T _ {uv}+r_vT _ {uu}).
$$

Thus $X\ge X(0,v)=F(0,v)/(4a')\ge\delta v/(4a)$, and on a transverse segment with $r\ge a/2$ we have

$$
X\le e^{2/\delta}X(0,v)\le C v/a,\qquad C=e^{2/\delta}.
$$

Indeed the mass loss along the segment is at most $a/2$. These bounds are independent of the choice of $u$ coordinate. Put $D=a^2-r(s(v),v)^2$ and $d=D/a^2$. On $d\le1/2$,

$$
\int_0^{s(v)} w\thinspace du\le\frac{4a}{\delta v}(a-r)\le\frac{4D}{\delta v}.
$$

The mixed radius equation gives $\partial_v(a^2-r^2)\le\frac12\int_0^{s(v)}w\thinspace du$ at the ray, but this bound is too costly over many scales. Instead retain the mass term through the mixed logarithmic equation:

$$
\partial_v\log(w/r^2)(s(v),v)
=-2a'/a+\int_0^{s(v)}
\left[\frac{w}{r^2}\frac{3\chi-1}{2}-24\pi T _ {uv}\right]du.
$$

In particular, for $Y=b a^2$,

$$
\frac{d\log Y}{dv}\le\frac{8d}{\delta v}.
$$

## Use affine width instead of radius loss

Set $H(v)=\int_0^{s(v)}w(u,v)du$. Then $d\le 2CvH/a^2$. The inequality $(\log w) _ {uv}\le w/(2r^2)$ and $w(0,v)=1$ imply $\partial_v\log w\le H/a^2$ along this segment while $d\le1/2$. The preceding mixed logarithmic identity also gives $(\log Y)'\le2H/a^2$ directly. Therefore

$$
H'\le4a^2 b^2+H^2/a^2,\qquad
(\log Y)'\le 2H/a^2,\qquad H(v_0)=0.
$$

The absence of a linear term in $H$ is crucial. Put $J(v)=\int _ {v_0}^v H(t)/a(t)^2\thinspace dt$. As long as $d\le1/2$ and $J\le1/4$, one has $Y\le2Y_0$, and the integrating factor $e^{-J}$ gives

$$
H(v)\le32 Y_0^2\int _ {v_0}^v\frac{dt}{a(t)^2}
\le\frac{32 K Y_0^2 v_0}{\delta q^2(\gamma-2)}
\left(\frac{a(v)}{q}\right)^{\gamma-2}.
$$

Here $dt/t\le d\log a/\delta$. Since $Y_0=zq^3/v_0$, writing $B=32 K^2/[\delta(\gamma-2)]$ gives

$$
\frac{vH}{a^2}\le B z^2 q^2(a/q)^{2\gamma-4},\qquad
J\le\frac{B z^2 q^2}{\delta(2\gamma-4)}(a/q)^{2\gamma-4},\qquad
vb\le2Kzq(a/q)^{\gamma-2}.
$$

Choose $\epsilon>0$ so that

$$
2CB\epsilon^2<1/2,\quad
\frac{B\epsilon^2}{\delta(2\gamma-4)}<1/4,\quad
4K C\epsilon<\sqrt\delta/2,\quad \epsilon<\sqrt\delta .
$$

If $zq^{3-\gamma}\le\epsilon$, all bootstrap inequalities improve strictly up to the upper cone, since $a\le1$. The ray cannot reach the center under these inequalities. The radial null coordinates on each compact strip away from the center are smooth, and the crossing ray is not a boundary generator.

Finally,

$$
\frac{dr}{dv}=r_v-4Xr^2 b^2=\frac{F}{4X}-4Xr^2 b^2>0
$$

since $4Xrb\le4Cvb\le8CK\epsilon<\sqrt\delta$. At exit the ray is still moving outward, opposite the upper cone's inward radial direction, so $z'\ge\sqrt\delta$ by [the endpoint formula](dynamic.md).

## From a single ray to the volume

If $\gamma\le3$, simultaneous costs $z,z'<h$ are impossible for $h\le\epsilon$. If $3<\gamma<7/2$ and $0<h\le\epsilon$, simultaneous costs require $q<(h/\epsilon)^{1/(\gamma-3)}$. Since $|d\tau|=da/g\le da/\delta$, the [overlap integral](scattering.md) has

$$
M(h)\le (h/\delta)(h/\epsilon)^{1/(\gamma-3)}.
$$

Above $\epsilon$ use $M(h)\le h/\delta$. The integral of $M(h)h^{-4}$ converges uniformly since $1/(\gamma-3)>2$. This proves the stated conditional bound. The value $5/7$ comes from a sufficient condition. No optimal threshold or divergent example at equality is asserted.

## Remaining difficulty

The [candidate proof of a gap](gap.md) gives a very small $\delta$. It does not supply $\gamma<7/2$. The exact quantity to test on a cone is

$$
\log(v/v_0)-\gamma\log(a/q)=\int_q^a(1/g-\gamma)\thinspace\frac{dr}{r}.
$$

The uniform affine-stretch hypothesis is equivalent to this quantity being bounded above by $\log K$ on every subinterval. Large instantaneous compactness is harmless if the corresponding regions are sparse enough in logarithmic radius. It is enough for one of the two cones to pass. Even simultaneous failure on both cones would only defeat this sufficient test.

## Two checks of the exponents

At $c=7/10$ choose $\delta=3/10$, $\gamma=10/3$, $K=1$ and $\epsilon=10^{-5}$. The bound $C<3^7$ suffices for all the strict bootstrap inequalities. The small-cost overlap is then $M(h)\le h^4/(\delta\epsilon^3)$. Together with the large-cost tail this gives $\mathcal I\le36\pi^2/(\delta\epsilon^2)$. The [exact arithmetic check](check.py) tests the constants and the algebra of the two Hamilton equations, mixed derivative and mass identities. It does not check the proof as a whole.

For a countertest consider the **singular comparison** of [self-similar Vaidya infall, §2](https://arxiv.org/pdf/gr-qc/0608040#page=5). Write the advanced time as $t$ to distinguish it from affine parameter $v$. In the metric $-Fdt^2+2dt\thinspace dr+r^2d\omega^2$, $m=\lambda t$, an outgoing radial similarity ray $r=kt$ satisfies $2k=1-2\lambda/k$. Its affine equation is $t''+(\lambda/k^2t)(t')^2=0$, so $v\propto t^{1+\lambda/k^2}=t^{1/(2k)}$ when the affine origin is taken at the singular vertex. Thus $g=2k=F$. At $\lambda=1/25$ the two slopes $k=1/10$ and $2/5$ have exponents $5$ and $5/4$ in the very same geometry. At $k=1/7$ one gets $7/2$ exactly.

This shows why a lower bound on $F$ **on a single outgoing segment**, without using its history, cannot force the desired stretch exponent at high compactness. The exact similarity ray starts at a singular vertex. The [cutoff construction](width.md) shows that replacing the past vertex by a regular one still permits a long slow branch if future collapse is allowed. Neither calculation supplies a counterexample to 03 or 04.
