# Two weighted currents and an exact balance across scales

**Working derivation.** Use the same polar notation as [the momentum calculation](flux.md) in a smooth spherical diamond with regular center. Let

$$
U=D+2J+P,\qquad V=D-2J+P,\qquad W=D-P.
$$

Then $U,V,W\ge0$, $UV-W^2=4(DP-J^2)\ge0$. Here $W$ is transverse stress, unrelated to the cost of a light ray. Put $A _ +=U$, $A _ -=V$. For $\epsilon=\pm1$ and real $m$ consider the one-forms

$$
\alpha _ {\epsilon,m}=\frac{r^m}{F}(dM+\epsilon\omega),\qquad \omega=J\thinspace dr-sP\thinspace dt .
$$

On a null segment with sign $\sigma$, in increasing radius, the numerator is $r^mW\thinspace dr$ for $\sigma=\epsilon$ and $r^m A _ \epsilon\thinspace dr$ for $\sigma=-\epsilon$.

## 1. Cancellation

With $d\mathcal V=E\thinspace dt\wedge dr$,

$$
\boxed{\displaystyle
d\alpha _ {\epsilon,m}
=-\frac{\epsilon r^{m-1}}{2F}
\left[(1-(m+1)F)A _ \epsilon+(m-2)F W\right]d\mathcal V .}
$$

Indeed $rF_r=1-F-2D$, $r F_t=2sJ$. After removing $r^{m-1}/F$ and the area element, the product rule gives

$$
-\epsilon[(1-3F)W/2+2(DP-J^2)]
-2J(D+\epsilon J)+[(m+1)F-1+2D]\thinspace(J+\epsilon P).
$$

All quadratic stress terms cancel. The signs can be checked directly on flat vacuum and on balanced null streams. The power $m=2$ removes the remaining angular term. The power $m=-1$ yields the scale-invariant boundary measure used below.

## 2. The quadratic power controls both streams

Take a compact null rectangle away from the axis with $0<\delta\le F\le f<1/3$ and maximal radius $R$. Let $\Delta M$ be the mass change between the two spatial corners. Then for either $\epsilon$

$$
\int _ \mathcal R \frac{r(1-3F)}{2F}A _ \epsilon\thinspace d\mathcal V
\le\frac{2 R^2}{\delta}\Delta M .
$$

The sign of the source is fixed. On either monotone boundary route the unsigned current ranges between zero and $2r^2dM/F$. The difference of the two integrals is bounded by the larger. Adding the two estimates gives

$$
\int _ \mathcal R rD\thinspace d\mathcal V
\le \frac{4 f R^2}{(1-3f)\delta}\Delta M.
$$

This applies even to parallel radial streams, which were invisible to the unweighted bulk term. The bound has a scale and a gap dependence. For $r\ge R/2$ and $D\ge d_0$ it bounds the total quotient area occupied by arbitrary moving layers, independently of their number. Outside $F<1/3$ the sign can change.

## 3. A one-dimensional evolution for the logarithmic weights

Write the double-null metric as $-w\thinspace du\thinspace dv+r^2d\omega^2$ with the outgoing cone $u=0$, $w(0,v)=1$, $v$ affine on that cone. Write $a(v)=r(0,v)$ and $v(a)$ for its inverse. Let $Y=-w/r_u>0$, so $r_v=FY/4$. At fixed $v$ use $r$ increasing from the center to $a$. The focusing and mixed equations give

$$
\frac{d\log Y}{d\log r}=\frac{U}{F},\qquad
\frac{d(FY)}{d\log r}=(1-F-W)Y.
$$

Here $U=F H$ and $V=K/F$ in [the earlier stress notation](coupled.md). Along the boundary $a'=FY_a/4$, where subscript $a$ means evaluation at $r=a$. The quotient area in $(v,r)$ is $(Y/2)dv\wedge dr$ since $dt/dr| _ v=-1/s$ and $t_v| _ r=Y/(2E)$. The regular center allows the integral of $r^{-1}$ times stress along a transverse cut, because each stress variable is $O(r^2)$ there.

Put

$$
B(a)=\int_0^a \frac{W}{F}\thinspace\frac{dr}{r},\qquad
C(a)=\int_0^a \frac{U}{F}\thinspace\frac{dr}{r}=\log\frac{Y_a}{Y _ {\rm axis}(v(a))}.
$$

All integrands here lie on the incoming cut $v=v(a)$. Use a dot for $d/d\log a$. Applying the formula at $m=-1$ to a strip bounded by two such cuts, the axis and the outgoing cone gives

```math
\begin{aligned}
\dot B&=\frac{V_a}{F_a}+
\frac1{F_a}\int_0^a \frac{aY}{rY_a}
\left(\frac{V}{F}-3W\right)\frac{dr}{r},\\
\dot C&=\frac{W_a}{F_a}-
\frac1{F_a}\int_0^a \frac{aY}{rY_a}
\left(\frac{U}{F}-3W\right)\frac{dr}{r}.
\end{aligned}
```

One can obtain the signs by writing a form as $A\thinspace dv+B_1\thinspace dr$. Its exterior derivative is $(\partial_v B_1-\partial_r A)dv\wedge dr$. The derivative of the moving integral therefore includes $A+a' B_1$ at the outside boundary. On the axis the form vanishes.

In particular $\dot B$ contains exactly the outgoing focusing coefficient. Indeed $V_a/F_a=-d\log a'/d\log a$ by the radial null constraint, so

$$
\int_q^a \frac{V_t}{F_t}\frac{dt}{t}=\log\frac{a'(v(q))}{a'(v(a))}.
$$

Defining $g=va'/a$ as usual gives

$$
\log\frac{v(a)}{v(q)}=\log\frac aq+\log\frac{g(a)}{g(q)}+\int_q^a\frac{V_t}{F_t}\thinspace\frac{dt}{t}.
$$

The apparent singularity at $r=0$ in the source integral is integrable. It is important that the integral has the extra factor $aY/(rY_a)$, which cannot be replaced by one just because $Y$ increases in radius.

## 4. An exact interior cancellation and its limitation

On subtracting the two evolution laws,

$$
\dot B-\dot C=\frac{V_a-W_a}{F_a}+
\frac2{F_a}\int_0^a\frac{aY}{rY_a}
\left(\frac{D+P}{F}-3W\right)\frac{dr}{r}.
$$

The last integrand is nonnegative wherever $F\le1/3$. Near a regular center $F$ tends to one, and this term can be negative. There is no justified uniform bound on the size of $B$ or $C$ separately on a highly layered cut. The expression is a transport identity, not a solution of the conjecture.

## 5. Exact check with radiation

In spatially flat radiation FLRW take scale factor equal to conformal time $(v+u)/2$, comoving radius $(v-u)/2$, and cut $1\le u\le v$. Here the outer boundary is $u=1$ and the coordinate $v$ is **not** affine there. One has

$$
r=(v^2-u^2)/4,\quad w=(v+u)^2/4,\quad F=\frac{4uv}{(v+u)^2},\quad
W=1-F,\qquad U=2Wv/u,\quad V=2Wu/v.
$$

Direct integration on the cut gives

$$
B=\log\frac{2v}{v+1}-\frac12+\frac1{2v},
\qquad C=\log\frac{(v+1)^2}{4v}.
$$

The [symbolic calculation](flux_check.py) differentiates these integrals, checks the two moving-boundary terms plus their interior sources, and checks the focusing equation using $r_v/w$ to account for the nonaffine coordinate. This is a local solution used for verification only. See the [record](flux_checks.txt), [signed integral criterion](interior.md) and [angular test](angular.md).
