# A transverse focusing test with a critical average of 10/9

**Working proposition.** In the smooth centered spherical setting of [the cone argument](cone-test.md), let $0<\delta\le F\le1$ with any fixed $\delta$. A high compactness cutoff such as $8/9$ is unnecessary if a specified average on the incoming cuts is controlled. Below we give one such sufficient condition, then a sharper version retaining the angular distribution. It remains to decide which profiles can arise from the full evolution.

Use $U,V,W,Y$ from [the transport calculation](transport.md). Write $d_r$ for differentiation along a transverse cut, increasing in radius. Define

$$
\Lambda(a)=\frac1{F_a}\int_0^a\frac{a}{r}F^2\thinspace d_r\left(\frac{Y}{Y_a}\right),
\qquad
B(a)=\int_0^a\frac{W}{F}\frac{dr}{r}.
$$

They are nonnegative, independent of constant affine rescaling, and dimensionless. The measure in the first expression is the radial change of a normalized null expansion factor. It is nonnegative since $rY_r=YU/F$. Smoothness makes both integrals finite on each fixed cut. No hypothesis that the center has uniformly bounded derivatives across all diamonds is made.

Suppose for all $0<q<a\le1$, with constants common to the family, that

$$
B(a)-B(q)\le L+\beta\log(a/q),\qquad
\int_q^a\Lambda(t)\frac{dt}{t}\le L+\ell\log(a/q)
$$

where $L,\beta,\ell\ge0$ and $\beta+9\ell/4<5/2$. Then $\mathcal I$ is uniformly bounded by a constant depending only on these constants and $\delta$. In particular if $B$ has uniformly bounded upward excursions, $\ell<10/9$ suffices. The number $10/9$ belongs to this proof. No claim of an optimal physical threshold is intended.

## Proof and an exact remainder

Put

$$
R=\frac VF-3W+\frac94 FU .
$$

At $U>0$ one has

$$
R=\frac{UV-W^2}{FU}+\frac{(W-\tfrac32 FU)^2}{FU}\ge0.
$$

At $U=0$ the determinant condition forces $W=0$, giving $R=V/F$. The coefficient $9/4$ is optimal for this pointwise relaxation. Equality occurs at $U>0$, $W=(3/2)FU$ and $V=(9/4)F^2U$. Such stresses are algebraically those of a single radial direction cosine, with azimuthal directions averaged. No smooth positive-volume gas is claimed to attain exact equality at positive density.

The first [transport law](transport.md) now gives an exact identity for any interval:

$$
\log\frac{v(a)}{v(q)}
=\log\frac aq+\log\frac{g(a)}{g(q)}
+B(a)-B(q)+\int_q^a
\left(\frac94\Lambda(t)-\mathcal R(t)\right)\frac{dt}{t},
$$

$$
\mathcal R(a)=\frac1{F_a}\int_0^a\frac{aY}{rY_a}R\thinspace\frac{dr}{r}\ge0,\qquad
g=\frac{va'}a.
$$

The identities $d_r(Y/Y_a)=(Y/Y_a)(U/F)\thinspace dr/r$ and $V_a/F_a=-d\log a'/d\log a$ fix both weights. By [the cone inequality](dynamic.md), $\delta\le g\le1$. Dropping the last nonnegative contribution with its minus sign gives the affine power bound with $K=\delta^{-1}\exp(13L/4)$ and exponent $1+\beta+9\ell/4<7/2$. Increase the exponent above two if necessary, still below $7/2$. This proves the implication by [the overlap estimate](cone-test.md). Either orientation suffices.

## A stronger version that avoids overcharging the center

One may replace $(9/4)\Lambda$ in the upper estimate by

$$
\mathcal N(a)=\frac1{F_a}\int_0^a \frac{aY}{rY_a}
\left(3W-\frac VF\right) _ +\frac{dr}{r}.
$$

This satisfies $0\le\mathcal N\le(9/4)\Lambda$. It charges only the part of a cut where transverse stress is sufficiently large compared to the opposite radial null stress. In particular if $V\ge3FW$ throughout, it is zero. If the integrated upper bound on $\mathcal N$ has slope $n$, it suffices that $\beta+n<5/2$. An even stronger version keeps the signed term, as in the exact identity.

The distinction matters in the [optical cylinder](optical-notes.md). On such an annulus $F=1/3$, $D=1/3$, $P=J=0$, $U=V=W=1/3$, and $Y$ is proportional to radius on any cut. The annulus contributes nothing to $\mathcal N$, but its contribution to $\Lambda$ is logarithmic in the ratio of radii if the outer endpoint is fixed there. The cylinder is a local stress test only. There is no regular central extension of that exact profile to radius zero.

## A criterion stated using only transverse mass concentration

Assume for all cuts and $0<r\le a$ that

$$
\chi(r)=2M(r)/r\le C(r/a)^\nu,\qquad C>0,\quad \nu>1 .
$$

On an incoming cut $2\thinspace d_r M=(U+W)dr$. Thus

$$
0\le B(a)\le\frac{C}{\delta}(1+1/\nu),\qquad
\Lambda(a)\le \frac{C}{\delta}\left(1+\frac{2}{\nu-1}\right).
$$

Indeed $F Y/Y_a\le1$, and integration by parts bounds the two quantities by $\delta^{-1}\int_0^a2\thinspace dM/r$ and $\delta^{-1}a\int_0^a2\thinspace dM/r^2$, respectively. The lower endpoints vanish. For this coarse example the smallness condition can be much more restrictive than the earlier compactness theorem. It illustrates why a central profile with controlled total mass can still fail a weighted test.

The main benefit of the signed identity is diagnostic. In a sequence with unbounded ray integral and a common gap, **on both orientations** either the transverse angular integral $B$ must have large upward excursions, or the source deficit must accumulate at a rate that defeats the stated criterion. This is a necessary disjunction, with no proof that either behavior occurs.
