# A transverse moment bound for dynamical spherical diamonds

**Working proof for review.** The sufficient compactness cutoff in [the cone test](cone-test.md) improves from $5/7$ to **$55/63$**. In the smooth centered spherical setting of that test, assume throughout the diamond

$$
0\le 2M/r\le c<55/63 .
$$

Then $\mathcal I\le C(c)$ for [Question 04](04-rays.md). Both tips lie on the center. No conformal flatness, stationarity or decay of derivatives is assumed. The cutoff concerns the proof, with no implication that any new physical phenomenon occurs at that value.

A [subsequent weighted estimate](coupled.md) uses the stress determinant to reach $8/9$ inclusively. It removes the pressure restriction from the first row of §4. The second row reaches higher compactness with a tangential pressure restriction.

## 1. A family of monotone quantities

Use $u=0$ on the lower cone with $v$ affine there, $w(0,v)=1$, $a(v)=r(0,v)$ and $a(V)=1$. At each $v$ integrate along the entire transverse segment from this cone to the regular axis $u_c(v)$. Set $F=1-2M/r$ and $X=-r_u/w$. Then $r_v=F/(4X)$ and $X_u\ge0$. Define

$$
L_p(v)=\int_0^{u_c(v)} r^p w\thinspace du,\qquad p\ge4.
$$

By [the mixed derivative identity](pressure.md), where $r>0$,

$$
(\log(wr^4)) _ {uv}=\frac{w}{2r^2}(3F-1).
$$

Integrate in $u$, multiply by $r^p w$, integrate again, and differentiate the moment. With $J_p(u,v)=\int_u^{u_c(v)}r^p w\thinspace d\tilde u$ this gives

$$
a^4(L_p/a^4)'=
\int_0^{u_c}\left((p-4)\frac{r^{p-1}w}{4X}F+
\frac{w(3F-1)}{2r^2}J_p\right)\thinspace du .
$$

The moving endpoint contributes zero. The double integral is absolutely convergent at the regular center since

$$
0\le J_p=\int_0^{r(u,v)}\frac{t^p}{X(t,v)}\thinspace dt\le\frac{r^{p+1}}{(p+1)X(u,v)} .
$$

Here $X(t,v)$ denotes $X$ in the radius variable, nonincreasing as radius increases. Where $3F-1\ge0$ both terms in the derivative are nonnegative. Else the upper estimate for $J_p$ is a **lower** estimate for its negative multiple. Consequently

$$
a^4(L_p/a^4)'\ge
\int_0^{u_c}\frac{r^{p-1}w}{4X}
\left((p-4)F-\frac{2(1-3F) _ +}{p+1}\right)du .
$$

The bracket is nonnegative when $F\ge2/((p-1)(p-2))$. This gives a monotone **increasing** ratio in contrast to the decreasing ratio for $p=3$ in [the earlier calculation](pressure.md). This argument is local to the diamond. It needs the signs of the null stresses and the trace-free equations, without the full particle transport equation.

## 2. The affine exponent

Let $F\ge\delta>0$ throughout. The same [transverse comparison](cone-test.md) gives $X\ge\delta v/(4a)$ everywhere and $X\le C _ \delta v/a$ for $a/2\le r\le a$, where $C _ \delta=e^{2/\delta}$ suffices. Thus

$$
l\thinspace\frac{a^{p+2}}v\le L_p(v)\le U\thinspace\frac{a^{p+2}}v,\qquad
l=\frac{1-2^{-p-1}}{(p+1)C _ \delta},\quad U=\frac4{(p+1)\delta}.
$$

The missing power of $a$ in an estimate of this kind can change the conclusion. One comes from $dr$, another from $1/X$. If $L_p/a^4$ is nondecreasing then for $0<v_0\le v\le V$,

$$
\frac{v}{v_0}\le\frac{U}{l}\left(\frac{a(v)}{a(v_0)}\right)^{p-2}.
$$

Take $p=\gamma+2$. The two requirements are

$$
2<\gamma<7/2,\qquad \delta\ge\frac{2}{\gamma(\gamma+1)} .
$$

Such a $\gamma$ exists whenever $\delta>8/63$, since the right side decreases to $8/63$ at the upper endpoint. The [ray bootstrap and overlap estimate](cone-test.md) apply with $K=U/l$ and yield the stated conclusion. At $\delta=8/63$ this calculation only gives exponent $7/2$. The [endpoint integral test](width.md) explains the possible logarithmic loss. No divergent example follows.

**Concrete check.** For $c=6/7$ take $\gamma=13/4$, $p=21/4$. The required $\delta$ is $32/221>1/7$, so this particular choice fails. Increasing to $\gamma=10/3$, $p=16/3$ gives $9/65<1/7$. Simultaneous small costs then have overlap $O(h^4)$. The former estimate from $1/\delta$ would only give exponent 7.

## 3. Allowing excursions

Define $K_p(F)=(p-4)F-2(1-3F) _ +/(p+1)$ and the nonnegative transverse deficit

$$
D_p(v)=\frac v{L_p(v)}\int_0^{u_c(v)}
\frac{r^{p-1}w}{4X}[-K_p(F)] _ +\thinspace du .
$$

For a fixed $p\in(4,11/2)$ it suffices that every interval obey

$$
\int _ {v_0}^{v}D_p(t)\frac{dt}{t}
\le D+\beta\log\frac{a(v)}{a(v_0)},\qquad
D\ge0,\quad 0\le\beta<11/2-p .
$$

Indeed $d\log(L_p/a^4)/d\log v\ge-D_p$ and the affine exponent becomes $p-2+\beta$, with constant $e^D U/l$. Any uniform $\delta>0$ is allowed in this argument. Large compactness restricted to a small inner region of each transverse segment can cost very little.

For example, suppose on every segment the bad set $F<2/((p-1)(p-2))$ lies at radii $r\le \eta(v)a(v)$. The bounds $1/X\le4a/(\delta v)$, $[-K_p] _ +\le2/(p+1)$ give

$$
D_p(v)\le\frac{8\eta(v)^p}{p(p+1)l\delta^2}.
$$

This controls the deficit even if the bad set occurs on every segment. The condition is most useful when high compactness occurs away from the boundary. The [boundary Weyl test](pressure.md) may be better when the bad set is extensive but has sufficient transverse pressure. An estimate on the exact signed derivative could also exploit positive contributions that were discarded here.

## 4. An additional criterion reaching and passing eight ninths

Write $\chi=1-F$ and $P _ \perp=16\pi r^2T _ {uv}/w$ as in [the Weyl formula](pressure.md). In addition to $\delta\le F\le1$ suppose

$$
P _ \perp\le b\chi\qquad\text{wherever }F<1/3 ,
$$

with a fixed $0\le b<1$. No extra pressure requirement is made at low compactness or at the regular center. Then the ray estimate holds in particular for either of these pairs, inclusive:

| Lower bound $\delta$ | Upper bound on $\chi$ | Allowed $b$ |
| --- | --- | --- |
| $1/9$ | $8/9$ | $2/3$ |
| $1/10$ | $9/10$ | $1/3$ |

This is an implication about any solution meeting the assumptions. It does not construct scattering solutions attaining those compactness values.

**Transverse comparison.** On a fixed incoming segment put $Y=1/X$ and use radius as the coordinate. Then $Y$ is nondecreasing. From $4r_v=FY$ and $r _ {uv}=-w(\chi-P _ \perp)/(4r)$ we have

$$
\frac{d(FY)}{d\log r}=(\chi-P _ \perp)Y .
$$

Fix an outer point with $F(r)=f<1/3$ and let $Z(t)=F(t)Y(t)/Y(r)$, $t\le r$. While $F(t)<1/3$,

$$
\frac{dZ}{d\log t}\ge(1-b)(Y(t)/Y(r)-Z).
$$

For a fixed inner $x\le t\le r$ in this connected region, $Y(t)\ge Y(x)$. Integration with $\alpha=1-b$ gives

$$
\frac{Y(x)}{Y(r)}\le \frac{f}{1-(1-F(x))(x/r)^\alpha}.
$$

There is a first point $x_0$ going inward with $F(x_0)=1/3$ since the center is regular. For $x\le x_0$ monotonicity bounds the ratio by the estimate at $x_0$. In both cases

$$
\frac{Y(x)}{Y(r)}
\le f\max\left\lbrace 3,\ \frac1{1-(1-\delta)(x/r)^\alpha}\right\rbrace .
$$

Thus $J_p\le f Y(r)r^{p+1}B$ with

$$
B=\int_0^1 t^p\max\left\lbrace 3,\ \frac1{1-(1-\delta)t^\alpha}\right\rbrace dt .
$$

At the outer point the integrand of the exact derivative in §1 is bounded below by $r^{p-1}wf/(4X)$ times

$$
p-4-2(1-3\delta)B .
$$

Points with $F\ge1/3$ already had the correct sign. Taking $p=109/20$ gives exponent $69/20<7/2$. For the two pairs in the table the last expression exceeds $3/100$. To check without quadrature, put $s=1-\delta$, $N=100$. A majorant for $B$ is

$$
\sum _ {j=0}^{N-1}\frac{s^j}{p+1+\alpha j}
+\frac{s^N}{\delta(p+1+\alpha N)}
+\frac{3}{p+1}\left(\frac{2}{3s}\right)^{6/\alpha}.
$$

Indeed the first two terms majorize the integral of the reciprocal, and the constant 3 can exceed the reciprocal only for $t<(2/(3s))^{1/\alpha}$. We used $p+1>6$. Both exponents $6/\alpha$ are integers. [Exact checks](check.py) use rational numbers for all three terms.

The comparison adds information precisely where the crude derivative test fails. At $F=1/9$ its old bracket for $p=11/2$ is $-1/26$. Also at this value of $F$, the boundary test that asks for $P _ \perp\ge 1-\gamma F$ at each point would require $P _ \perp>11/18$ for $\gamma<7/2$, whereas the first row here permits $P _ \perp\le16/27<11/18$. The new estimate uses the **inside** of the cone. A low tangential pressure forces the inward weight $Y$ to decrease, reducing the integral $J_p$ that comes with the bad sign.

## 5. Remaining obstruction

The [pointwise gap argument](gap.md) would give only $\delta=10^{-12}$ in the global polar class of 03. It does not prove the deficit bound. Static configurations satisfy [a separate estimate](static.md) that uses radial pressure balance. The inequalities $T _ {uv}^2\le T _ {uu}T _ {vv}$ and positive mass do not by themselves give the pointwise pressure hypothesis used here. A dangerous geometry would combine low pressure on the boundary with a persistent interior layer of high pressure that keeps $J_p$ large. Testing whether this can persist under the full coupled dynamics is the next step. General time-dependent configurations, off-center diamonds and the nonspherical conjecture remain open.
