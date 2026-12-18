# The product of the two costs is a curvature integral

**Working identity, 18 December 2026.** Consider a centered spherical diamond with two smooth expanding boundaries and regular center as in [the strip calculation](scattering.md). Work at positive radius with $F\ge\delta>0$ and $F\le g\le1$ on both cones. Assume a smooth double-null chart on the interior up to both open boundaries and their intersection. The formula below applies to *every* crossing ray of nonzero angular momentum. It is indifferent to radial reversals. There is no assumption that different rays have different endpoint positions.

## 1. The region between a ray and the outer corner

Write the radial metric as $-w\thinspace du\thinspace dv$, increasing to the future, with lower cone $u=0$, upper cone $v=V$. Use $v$ as affine on the first cone and $U-u$ as affine on the second, with tips at $(0,0)$ and $(U,V)$. Separable changes of $u,v$ can arrange $w(0,v)=w(u,V)=1$. The product of the two scaling factors at their common corner is then fixed. The remaining reciprocal rescaling will cancel.

Write $R=r(0,V)$, $A=w/r^2$ and $H=\partial_u\partial_v\log A$. A ray enters at $(0,v_0)$ and exits at $(u_1,V)$. Its radial projection is a strictly increasing graph $u=u _ \gamma(v)$ even when $r$ reverses. Define the region and the signed integral

$$
D _ \gamma=\lbrace v_0\le v\le V,\ 0\le u\le u _ \gamma(v)\rbrace ,
\qquad \Psi _ \gamma=\int _ {D _ \gamma} H\thinspace du\thinspace dv .
$$

In the trace-free model the [mixed equations](pressure.md) give

$$
H=\frac{w}{2r^2}\big(3\chi-1-3W\big),\qquad
\chi=2M/r,\quad W=16\pi r^2T _ {uv}/w .
$$

The measure $H\thinspace du\thinspace dv$ is unchanged by separate increasing reparametrizations. It is the mixed derivative for the conformally rescaled metric $-A\thinspace du\thinspace dv$ on the radial quotient. In particular it includes the term $-w/(2r^2)$ even in flat space.

Set $q=r(0,v_0)/R$, $q'=r(u_1,V)/R$. A star denotes the value at the waist for the given cone. The boundary factors are

$$
L _ -(q)=\frac{v_0}{V q^3},\qquad
L _ +(q')=\frac{U-u_1}{U(q')^3},\qquad
C _ {\ast}=\frac{g _ {-\ast}g _ {+\ast}}{F _ {\ast}}.
$$

Here the subscripts indicate lower and upper cones, respectively. The two costs divided by angular momentum satisfy

$$
\boxed{z _ -z _ +=C _ {\ast} L _ -(q)L _ +(q')\thinspace e^{-\Psi _ \gamma}.} \tag{1}
$$

**Derivation.** For angular momentum $L>0$, write $a=-p_u/L$ and $b=-p_v/L$. Then $ab=A/4$. The radial Hamiltonian after conformal rescaling and normalization is $-2ab/A+1/2$ on the null shell. Hamilton's equations give $d\log b/dv=\partial_v\log A$ along the ray, a partial derivative on the right. Integrate from entry to exit and compare with $u=0$:

$$
\frac{b _ {\rm exit}}{b _ {\rm entry}}=
\frac{A(0,V)}{A(0,v_0)}e^{\Psi _ \gamma},\qquad
a _ {\rm exit}b _ {\rm entry}=\frac{A(u_1,V)A(0,v_0)}{4A(0,V)}e^{-\Psi _ \gamma}.
$$

Multiplying by $v_0(U-u_1)/(q q')$ gives (1) since the boundary values of $w$ are one and $UV/(4R^2)=g _ {-\ast}g _ {+\ast}/F _ {\ast}$. This also checks the exponent three in the two boundary factors. The strip variables are dimensionless. The two affine scales separately need no uniform normalization.

## 2. A criterion permitting concentration

Suppose a family has a common boundary gap $\delta$. Define the measured excess along a ray by

$$
T _ \gamma=\Psi _ \gamma-\log L _ -(q)-\log L _ +(q').
$$

There are two useful sufficient tests.

* If $T _ \gamma\le B$ uniformly, then $z _ -z _ +\ge\delta^2 e^{-B}$. No ray has both costs below $\delta e^{-B/2}$.
* If $T _ \gamma\le B+\alpha\log(1/(q q'))$ for some $0<\alpha<1/2$, the phase volume is uniformly bounded. Indeed write $b_0=\delta e^{-B/2}$. If both costs are below $h<b_0$, either $q$ or $q'$ is less than $(h/b_0)^{1/\alpha}$. Projecting onto the corresponding strip, using preservation of strip area and $|d\tau _ {\rm strip}|=dq/g$, yields

$$
M(h)\le\frac{2h}{\delta}(h/b_0)^{1/\alpha}.
$$

The [overlap integral](scattering.md) is finite uniformly since $1/\alpha>2$, and for $h\ge b_0$ one has $M(h)\le h/\delta$. At $\alpha=1/2$ this proof loses a logarithm.

A version with **no ray tracing** uses the geometry of the rectangle $[0,u_1]\times[v_0,V]$. Its intersection with the diamond contains $D _ \gamma$. Replace $\Psi _ \gamma$ by the integral of $H _ +=\max(H,0)$ there, interpreting it as an improper integral away from the axis. Test the displayed upper bound for *all* pairs $q,q'$. This is stronger than necessary and discards potentially large cancellation. In the trace-free setting $H _ +$ vanishes near the regular center of any fixed smooth compact diamond. The size of the neighborhood need not be uniform. Even very thin layers can pass the test if the **sum of their integrals** is sufficiently small, independently of their peak values.

For example a uniform bound on the integral of $H _ +$ over the entire diamond and boundary lower bounds $s _ \pm(q)/s _ {\pm \ast}\ge k q^{3+\alpha}$ on both cones suffice, with $k>0$ and $0\le\alpha<1/2$. Here $s _ \pm$ are affine distances from the respective tips. This example overlaps with [the one-cone criterion](cone-test.md). The signed form (1) can use cancellations unavailable in that example.

## 3. Two falsification tests

In the unit flat diamond put $v=t+r+1$, $u=t-r+1$ so $V=U=2$, $A=4/(v-u)^2$. Then $H=-2/(v-u)^2$, $C _ {\ast}=1$ and $L _ \pm(q)=q^{-2}$. Hence (1) gives $z _ -z _ +\ge1$. More precisely, if $a_0$ is the tangent of the entry half-angle and $t_0=1-q$, the straight line has

$$
u _ \gamma(v)=\frac{2q a_0^2(v-2q)}{2q+(1+a_0^2)(v-2q)} .
$$

Integrating $H$ first in $u$ gives $2/v-2/(v-u _ \gamma(v))$. This is the derivative of $\log(v^2/(v^2+a_0^2(v-2q)^2))$. Evaluating at $2q$ and $2$ gives $\Psi _ \gamma=-\log(1+t_0^2a_0^2)$, exactly the factor required by the independent [flat scattering map](boundary-map.md). The [symbolic checks](flux_check.py) verify the trajectory, primitive and product separately.

In any spherical metric globally conformal to Minkowski in the diamond, $w/r^2$ is unchanged in the same coordinates. Thus $H$ is negative there and stays negative after affine normalization of the cones. In the [scalar-flat class](scalar-flat.md), the two-sided bound $\delta/b\le f'\le1/b$ implies $q=f(x)\le x/b$ on the lower cone, and the same for the upper cone with the reflected function. Also $s(q)/s _ {\ast}\ge\delta^2 x$. Consequently $L _ \pm(q)\ge\delta^2 b/q^2$ on both sides. In this model one need not assume the field-equation bound $g\ge F$. Indeed $g=(\int_0^x\Omega^2\thinspace dl)f'(x)/(\Omega(x)^2 f(x))\ge\delta^3$ on both cones, which suffices for both the width and the waist estimate.

The [divergent conformal example](conformal.md) has the same sign of $H$. It lacks the uniform boundary gap. A sign assertion on $H$ alone would give the wrong conclusion.
