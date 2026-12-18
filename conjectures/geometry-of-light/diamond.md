# Long interiors need a history

**Working proof, 17 December 2026.** No independent review or priority claim. This note concerns an integrated consequence of [Question 03](../03-gravity.md). A [separate proposed proof of the pointwise gap](gap.md) now uses the local estimate below.

## A local estimate on a null rectangle

Use $G=c=1$, $\Lambda=0$, and a smooth spherically symmetric solution of the Einstein–massless Vlasov system. Write the metric as $-w\thinspace du\thinspace dv+r^2d\omega^2$ with $w>0$. Both null coordinates increase to the future. Suppose a **whole** compact rectangle $D$ lies in $r_u<0<r_v$, $0\le\chi=1+4r_u r_v/w<1$, and $a\le r\le b=a+d$ with $0<d\le a/1024$.

For any spacelike radial graph joining its opposite spatial corners, its proper length $L$ satisfies

$$
L^2\le 65\thinspace a d .
$$

The same upper bound holds for $\mathcal A=\int_D w\thinspace du\thinspace dv$, twice the proper spacetime area of the radial quotient. The constants are deliberately loose. The estimate allows $1-\chi$ to be arbitrarily small.

### Identities

Write $T _ {ij}$ for covariant components. The mass shell integral expresses the $u,v$ block as a Gram matrix, with $p_u,p_v$ of the same sign. Thus $T _ {uu},T _ {vv},T _ {uv}\ge0$ and $T _ {uv}^2\le T _ {uu}T _ {vv}$. The local field equations are

$$
(r^2) _ {uv}=-w/2+8\pi r^2 T _ {uv},\qquad
(\log w) _ {uv}=\frac{w\chi}{2r^2}-16\pi T _ {uv},
$$

$$
\partial_u(-r_u/w)=4\pi rT _ {uu}/w,\qquad
-\partial_v(r_v/w)=4\pi rT _ {vv}/w.
$$

See [Moschidis, equations (2.36)–(2.39) and the trace identity, p. 24](https://arxiv.org/pdf/1812.04268#page=24). These are local equations specialized here to zero cosmological constant. No AdS boundary condition or instability result enters.

### Proof

1. **A conditional coordinate bound.** Suppose first that $\mathcal A\le a^2/10$. Reparametrize $u,v$ separately so $D=[0,U]\times[0,V]$ and $w=1$ on $u=0$ and $v=0$. In coordinates with origin already fixed take the two derivatives of the reparametrizations to be $w(u,0)$ and $w(0,v)/w(0,0)$. The integral $\mathcal A$ is invariant. On any subrectangle the absolute mixed corner difference of $r$, or of $r^2$, is at most $d$, or $b^2-a^2$, respectively. Indeed it is the difference of two increments with the same sign.

   Expanding the first field equation gives $r _ {uv}=-w\chi/(4r)+4\pi rT _ {uv}$. Hence

   ```math
   4\pi a\int_D T _ {uv}\le d+\mathcal A/(4a),\qquad
      \int_D |(\log w) _ {uv}|\le 4d/a+3\mathcal A/(2a^2)<1/5 .
   ```

   Integrals without a measure use $du\thinspace dv$. Integrating from the normalized sides yields $k^{-1}\le w\le k$ with $k=5/4$, since $\log(5/4)\ge 1/5$.

2. **Control the outer quarter.** Put $Q=[0,U/2]\times[V/2,V]$. The function $X=-r_u/w$ is positive and increasing weakly in $u$. Integrating $wX$ from $U/2$ to $U$ gives $X(U/2,v)\le 2kd/U$. Likewise $Y=r_v/w$ decreases weakly in $v$ and $Y(u,V/2)\le 2kd/V$. Integrating the focusing equations on $Q$ gives

   ```math
   \int_Q T _ {uu}\le\frac{k^2dV}{4\pi a U},\qquad
      \int_Q T _ {vv}\le\frac{k^2dU}{4\pi a V},\qquad
      \int_Q T _ {uv}\le\frac{k^2d}{4\pi a}.
   ```

   The last step uses the Gram inequality and integral Cauchy–Schwarz. The product cancels the aspect ratio. Now integrate the equation for $r^2$ on $Q$:

   ```math
   \frac{UV}{4k}\le\int_Qw\le 2(b^2-a^2)+16\pi b^2\int_Q T _ {uv}
      \le 4bd+4k^2 b^2d/a.
   ```

   Consequently, with $x=b/a\le1025/1024$,

   ```math
   kUV\le16k^2(x+k^2 x^2)ad<65ad .
   ```

3. **Remove the condition.** If $\mathcal A\ge a^2/10$, grow a subrectangle continuously from one corner in the original coordinates until its integral equals $a^2/10$. The same $a,d$ apply. Steps 1 and 2 would imply $a^2/10\le kUV<65ad\le65a^2/1024$, a contradiction. Thus the estimates apply on the whole rectangle. Along a spacelike radial graph the coordinates are monotone in opposite senses. Cauchy–Schwarz gives $L=\int\sqrt{w|du|\thinspace|dv|}\le\sqrt{kUV}$. This proves the estimate.

## When does the whole rectangle exist?

For the class in Question 03, fix one polar areal time and a radial interval $[a,b]$, $a>0$. Write $F=1-2m/r$. In the polar metric the two radial null speeds are $\pm e^\mu\sqrt F$. Let $M$ be the ADM mass. Choose $B>\max(b,4M)$. Since $m(t,B)\to0$ at both ends of time and $m_r=4\pi r^2\rho\ge0$, eventually $F\ge1/2$ for every $r\ge a$, using $m\le M$ outside $B$. The radial lapse equation and $0\le p_r\le\rho$ give

$$
-\mu(t,r)=\int_r^\infty\frac{m/s^2+4\pi s p_r}{F}\thinspace ds\le 4M/a.
$$

Thus the inward and outward rays launched toward one another from the two endpoints must meet in the future and likewise in the past. They stay in the closed annulus until meeting. Smoothness and uniqueness for each family of radial null ODEs give a null rectangle bounded by these four segments. Every ray from an intermediate radius meets the opposite family in this region in the corresponding time direction. The labels given by intersection with the original time slice supply double-null coordinates. No center or caustic is crossed. Positivity of $m$ and the polar metric supply $0\le\chi<1$. This is where the history enters. Merely solving the constraints on the slice does not give the rectangle.

## Consequences on polar slices

For each dyadic shell $[s/2,s]$, split into 1024 equal intervals. The length on each is at most $\sqrt{65/2048}\thinspace s$. Summing over each shell and then $s=R,R/2,\ldots$ gives

$$
\ell_R=\int_0^R\frac{dr}{\sqrt F}\le 2\sqrt{65\cdot512}\thinspace R<365R,\qquad
V_R\le 4\pi R^2\ell_R.
$$

With $z=\sqrt F$ and $m=r(1-z^2)/2$, integration by parts gives the local energy integral

$$
U_R=\int_0^R\frac{dm}{z}
=\frac12\int_0^R(z+z^{-1})\thinspace dr-Rz(R)\le\ell_R .
$$

In fact $U_R\le(1460+\sqrt2)m(t,R)$. Split at $\min(R,4m(t,R))$, use the length bound inside and $F\ge1/2$ outside. The zero-mass case is immediate.

For the occupation entropy and fixed species count of [Question 03](../03-gravity.md), $s\le K\rho^{3/4}$ with $K=(4/3)(g _ {\ast}\pi^2/30)^{1/4}$ in Planck units. Hölder gives

$$
S_R\le K U_R^{3/4} V_R^{1/4}\le365K(4\pi)^{-1/2} A_R^{3/4},\qquad A_R=4\pi R^2.
$$

A thinner consequence is $\int_a^{a+d}F^{-1/2}dr\le\sqrt{65ad}$. For example if $F\le\epsilon$ throughout this interval, $d/a\le65\epsilon$. The argument places no lower bound on the minimum of $F$ at an isolated point.

These are classical kinetic statements. They count neither black-hole microstates nor messages a receiver can decode. The radial stress condition would fail for some other matter fields, including a radial electric field. No extension to arbitrary matter is implicit.
