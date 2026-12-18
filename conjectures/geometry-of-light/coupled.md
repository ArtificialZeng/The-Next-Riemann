# A coupled stress estimate up to compactness eight ninths

**Working theorem for review.** Under the centered spherical assumptions of [the dynamical cone test](cone-test.md), take $0\le2M/r\le8/9$ throughout the diamond. Then $\mathcal I$ is uniformly bounded. This includes equality. The improvement over [the transverse moment estimate](moments.md) uses $T _ {uu}T _ {vv}\ge T _ {uv}^2$, with no additional upper bound on tangential pressure. The assumptions are local, with a regular axis and a chart covering all transverse segments. This result remains short of an unconditional proof in the spherical scattering class.

We give a short monomial certificate up to $22/25$ first, followed by a five-term polynomial to reach $8/9$. The calculation **assumes** a compactness bound throughout the diamond. It gives no dynamical analogue of a theorem asserting that every such spacetime must satisfy that bound. [A separate obstruction](barrier.md) limits this particular method even with arbitrary smooth weights.

## The two directions of pressure

Retain $X=-r_u/w$, $Y=1/X$, $F=1-\chi=4r_v/Y$, $P=16\pi r^2T _ {uv}/w$. On each fixed $v$ let the dot denote differentiation in $\log r$, increasing from the axis to the cone of radius $a(v)$. Define

$$
H=\frac{4\pi r^2T _ {uu}}{w^2 X^2},\qquad
K=64\pi r^2 X^2 T _ {vv}.
$$

Then $H,K,P\ge0$ and $HK\ge P^2$. The focusing, mixed radius and mass identities in [the null equations](diamond.md) give

$$
\dot Y=HY,\qquad
\dot F=\chi-P-FH,\qquad
F_v| _ u=\frac{Y}{4r}\big[F(\chi-P)-K\big].
$$

In the radial derivative use $\dot{(FY)}=(\chi-P)Y$. For the other identity use $F_v=\chi r_v/r-2M_v/r$ and $M_v=8\pi r^2(XT _ {vv}+r_v T _ {uv}/w)$. Keeping these derivatives distinct is necessary.

## A weighted moment and a radial boundary term

Fix

$$
\delta=3/25,\quad p=549/100,\quad n=9,\quad z=3,\quad k=7/500,\quad c=39/10000 .
$$

Set $x=\delta/F\in[\delta,1]$, $h(F)=1-k(1-x^z)/z$, $d=-h'(F)=kx^z/F$. For $r=r(u,v)$ put

$$
J(r,v)=\int_0^r t^p Y(t,v)h(F(t,v))\thinspace dt,\qquad
L(v)=J(a(v),v),\qquad b=\frac{(p+1)J}{r^{p+1}Y}.
$$

Since $Y$ is nondecreasing in radius and $0<h\le1$, we have $0\le b\le1$. Directly $\dot b=(p+1)(h-b)-Hb$. The moment $L$ is also $\int_0^{u_c(v)}r^pwh(F)du$.

We claim $L/a^4$ is nondecreasing. Differentiate the latter integral at fixed $u$ as in [§1 of the moment argument](moments.md). Only after differentiation convert $w\thinspace du$ to $-Y\thinspace dr$. With the order of the limits reversed,

$$
a^4(L/a^4)'=\frac14\int_0^a r^{p-1}Y^2 B\thinspace dr,
$$

$$
B=(p-4)Fh+\frac{2(3F-1)b}{p+1}-d[F(\chi-P)-K].
$$

The last term comes from differentiating $h$. The mixed term uses $J$ with the weight already included.

Put $q=c b^n x^z$. The quantity $r^pY^2q$ is nonnegative at $r=a$ and vanishes at the regular axis. Subtract its derivative in the integral, using

$$
\frac{\partial_r(r^p Y^2q)}{r^{p-1}Y^2}=(p+2H)q+\dot q .
$$

The remaining bracket is exactly

$$
B-(p+2H)q-\dot q=B_0+dK+(n-2-z)qH+(dF-zq/F)P ,
$$

$$
B_0=(p-4)Fh-kx^z(1-F)+\frac{2(3F-1)b}{p+1}
+\left(n(p+1)-p+\frac{z(1-F)}F\right)q
-n(p+1)c b^{n-1}x^z h .
$$

## Certifying the sign

By $HK\ge P^2$ it suffices in the pressure terms to prove

$$
dF-zq/F+2\sqrt{d(n-2-z)q}\ge0 .
$$

After multiplying by $F/x^z$ and writing $t=b^{n/2}$, the left side becomes

$$
kF-zct^2+2t\sqrt{kF(n-2-z)c}.
$$

This is increasing in $F$ and concave in $t\in[0,1]$. At $F=\delta$ the zero endpoint is positive, and at one the square comparison gives

$$
4k\delta(n-2-z)c-(zc-k\delta)^2=11079/2500000000>0 .
$$

It remains to check the polynomial $xB_0$ on the unit square. Divide the $b$ interval into four equal subintervals and substitute $b=(j+y)/4$ for $j=0,1,2,3$. In each square write the polynomial in the tensor product Bernstein basis of its two degrees $D,E$. If the monomial coefficients are $a _ {ru}$, the coefficients in this basis are

$$
\beta _ {ij}=\sum _ {r\le i,\ u\le j}a _ {ru}
\frac{\binom{i}{r}\binom{j}{u}}{\binom{D}{r}\binom{E}{u}} .
$$

This follows by the binomial theorem applied to each monomial. The basis is nonnegative and sums to one, so the smallest coefficient is a lower bound on the whole square. The [rational arithmetic certificate](coupled_check.py) gives a minimum over all four squares of

$$
1289778641/1495296000000>0.
$$

See [its output](coupled_checks.txt). The calculation uses no numerical grid. This yields $a^4(L/a^4)'\ge a^pY(a,v)^2q(a,v)/4\ge0$.

As $1-k/z\le h\le1$, [the two moment comparisons](moments.md) apply with the lower constant multiplied by $1-k/z$. Hence the cone stretch exponent is $p-2=349/100<7/2$. The [overlap bound](cone-test.md) now has exponent $1+100/49>3$ at small cost. This proves the stated implication.

## The stronger certificate at eight ninths

Set $\delta=1/9$, $k=3/125$, retain $p=549/100$, $z=3$, $x=\delta/F$, and the formulas for $h,d,J,L,b$ with the new parameters. Take

$$
q=\frac{x^2 b^7}{100000}
\left(1467b^2+118b^2 x+x^2(7854-13689b+5668b^2)\right).
$$

For arbitrary smooth $q(x,b)$ the residual after the same radial subtraction is $B_0+dK+U H+T P$ with

$$
U=bq_b-2q-xq_x,\qquad T=dF-xq_x/F,
$$

$$
B_0=(p-4)Fh-kx^3(1-F)+\frac{2(3F-1)b}{p+1}
-pq+\frac{xq_x(1-F)}F-(p+1)q_b(h-b).
$$

In particular the pressure terms are nonnegative if $U\ge0$ and either $T\ge0$ or $4dU-T^2\ge0$. This is the arithmetic-geometric mean inequality together with $HK\ge P^2$. We also need $q\ge0$ for the boundary term and $B_0\ge0$ for the pressure-free part.

The second part of [the same certificate](coupled_check.py) verifies the derivative identity, then proves the following strict signs on $[1/9,1]\times[0,1]$, including the continuous polynomial extensions at $b=0$.

| Polynomial required to be positive | Rectangles in the proof | Maximum depth |
| --- | ---: | ---: |
| $q/(x^2 b^7)$ | 1 | 0 |
| $U/(x^2 b^7)$ | 6 | 4 |
| $xB_0$ | 5 | 4 |
| At least one of $T/x^3$ and $(4dU-T^2)/x^6$ | 25 | 10 |

For reproducibility, form the coefficients on the unit square as before. First split at $x=1/9$ and retain the right interval. On an unresolved rectangle bisect the $x,b$ variables alternately starting with $x$. On a line of Bernstein coefficients the subdivision rule at fraction $t$ forms successive rows by replacing each adjacent pair $a,b$ by $(1-t)a+tb$. The first entries give the left interval, and the last entries in reverse order give the right interval. This is the binomial subdivision formula. Each leaf must have every coefficient positive for at least one of its required alternatives. Both children are verified. The program fails explicitly if the depth limit is exhausted. All arithmetic in the sign proof is rational.

These signs imply the same monotonicity and the same affine exponent $349/100$ as above. The lower comparison still holds since $h\ge 1-k/3>0$. This proves the claimed estimate up to and including $8/9$.

## A failed extension

The coefficients were found by numerical exploration and subsequently checked exactly. An early grid fit at $\delta=1/10$ failed even the necessary sign $U\ge0$ for this pointwise test. The last part of the script gives the rejected coefficients and checks $U/(x^2 b^6)=-7660219/31250000000$ at $x=1$, $b=3/5$. The grid had missed the negative value. This refutes that proposed certificate alone. The higher **conditional** threshold $9/10$ in [§4 of the moment argument](moments.md) still uses extra control of the pressure. The much smaller lower bound for $F$ in [03](gap.md) cannot be inserted in place of $1/9$. Off-center experiments, nonspherical geometry and the unrestricted two-end question remain open in this project.
