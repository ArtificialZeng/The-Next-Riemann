# Momentum in a null strip, with no inverse compactness gap

**Working result.** For spherical massless matter the boundary flux of a rescaled radial momentum current is dominated on every radial light ray by the change of Misner–Sharp mass. This leads to an integrated estimate on whole regions of high compactness, even when the boundaries move at light speed. The estimate is independent of any positive lower bound on $F$.

In the polar chart of [the annulus estimate](duration.md), write $F=1-2M/r>0$, $x=M/r$, $E=e^\mu/\sqrt F$, and $s=EF$ for the outward coordinate speed of radial light. Write $D=4\pi r^2\rho$, $P=4\pi r^2 p_r$, $J=4\pi r^2 j$ and $j$ positive outwards. In this note $P$ is radial. Assume zero trace, $0\le P\le D$ and $J^2\le DP$. The polar equations yield $M_r=D$, $M_t=-sJ$. For conventions see [Gundlach, Eqs. 7–11](https://arxiv.org/pdf/1610.08908#page=2). The identities and estimates below are derivations from these inputs.

## 1. A current and its source

Multiply the [momentum equation](duration.md) by $F$. The added product derivatives are $F_t J/F=2EJ^2/r$ and $F_r EP=2E(x-D)P/r$. Consequently

$$
\boxed{\displaystyle
\partial_t J+\partial_r(sP)
=\frac{E}{r}\left[\frac{3F-1}{2}(D-P)-2(DP-J^2)\right].}
$$

Define $d\mathcal V=E\thinspace dt\thinspace dr$, the area form of the radial quotient. With $\omega=J\thinspace dr-sP\thinspace dt$ and the orientation $dt\wedge dr$, the formula reads

$$
d\omega=-\mathcal D\thinspace d\mathcal V,\qquad
\mathcal D=\frac{(1-3F)(D-P)/2+2(DP-J^2)}r.
$$

For a gas, $D-P$ measures nonradial motion and $DP-J^2$ is $D^2$ times the variance of the radial direction cosine at a point, with local energy weighting. Both terms are nonnegative if $F\le1/3$. This sign needs no smallness of derivatives or homogeneity of the matter.

## 2. All four null sides

On a radial null segment of sign $\sigma=\pm1$, use radius as parameter so $dt=dr/(\sigma s)$. Then

$$
\omega=(J-\sigma P)\thinspace dr,\qquad dM=(D-\sigma J)\thinspace dr .
$$

The determinant assumption implies

$$
(D-\sigma J)^2-(J-\sigma P)^2=(D-P)(D+P-2\sigma J)\ge0 .
$$

As $D-\sigma J\ge0$, the total variation of the current on the segment is at most the absolute mass change, with no factor $1/F$. This holds for any subsegment of either cone. In fact the two currents $dM\pm\omega$ are nonnegative on both null directions oriented toward larger radius.

Consider a null rectangle whose inner and outer spacelike corners have masses $M_i,M_o$, all sides and interior in the regular polar chart at positive radius. Each of the two piecewise null routes from the inner to outer corner has monotone radius and hence total mass change $M_o-M_i$. By Stokes,

$$
\left|\int _ \mathcal R\mathcal D\thinspace d\mathcal V\right|\le 2(M_o-M_i).
$$

There is a better bound on the **positive part of the source integrated over a high-compactness subset**, if one allows a term for the complementary region. Namely, for $0<f<1/3$,

$$
\int _ \mathcal R\frac{2(DP-J^2)}r\thinspace d\mathcal V+
\frac{1-3f}{2}\int _ {\mathcal R\cap\lbrace F\le f\rbrace }\frac{D-P}{r}\thinspace d\mathcal V
\le 2(M_o-M_i)+
\int _ {\mathcal R\cap\lbrace F>1/3\rbrace }\frac{(3F-1)(D-P)}{2r}\thinspace d\mathcal V .
$$

In particular the last term vanishes if the rectangle stays in $F\le1/3$. If an entire diamond has an axis segment, one can use the two boundary cones between the axis and waist, plus the axis itself where both currents vanish by regularity. The same estimate then holds with $M_i=0$ and $M_o$ the waist mass.

## 3. A concentration test

If $F\le 1/3$ on the rectangle and a measurable subset $A$ has $F\le1/12$ and $D-P\ge d_0>0$, then

$$
\int_A \frac{d\mathcal V}{r}\le\frac{16}{3d_0}(M_o-M_i).
$$

This also applies to any union of moving layers inside the rectangle, once each event is counted once. If $0\le M_i$ and $r\le R$, $M_o\le R/2$ gives $\mathcal V(A)\le 8R^2/(3d_0)$. The proof never assumes that the layers remain at a fixed radius. The estimate is on radial spacetime area, not on a single null generator.

## 4. The boundary cost of changing the sign

The two null routes admit a useful exact bookkeeping rule. Let the route through the past corner be the lower one and the route through the future corner the upper one. In the $(t,r)$ orientation Stokes gives $\int _ \mathcal R\mathcal D\thinspace d\mathcal V=\int _ {\rm lower}\omega-\int _ {\rm upper}\omega$. The lower route goes from the inner to the past corner along $\sigma=-1$, then to the outer corner along $\sigma=+1$. The upper route uses the reverse signs. In particular

$$
2(M_o-M_i)-\int _ \mathcal R\mathcal D\thinspace d\mathcal V
=\int _ {\rm lower}(dM-\omega)+\int _ {\rm upper}(dM+\omega).
$$

All four terms are nonnegative. On the first segment of either route the integrand is $D-P$, and on the second it is $D+P\mp2J$ respectively. Thus part of the bound on the positive bulk source must pay for those angular and null stresses on the boundary as well.

**Remaining issue.** Purely parallel radial beams can have vanishing source. Also, the positive bulk contribution in a high-compactness region can be offset by the low-compactness term elsewhere. In the [two-end conjecture](04-rays.md) we need an estimate at every logarithmic scale along a generator. These identities by themselves have neither the needed scale summability nor an angular estimate outside spherical symmetry. A next approach is to use the mass as a coordinate and control radial dispersion by convexity.
