# A collision that beats the static number

**Scope.** A transparent timelike thin-shell model, with tangential radiation as the surface stress tensor, in units $G=c=1$. This calculation is a diagnostic for [Conjecture 03](03-gravity.md). It does not produce a smooth Einstein–Vlasov solution. The junction assumptions and deductions await independent review.

We examine two identical uncharged shells in otherwise empty spacetime with a regular flat center. Each has surface pressure $P=\sigma/2$. Assume an ordinary outward orientation on both sides, no surface energy exchange in the rest frame, and transparency at crossings, meaning both four-velocities continue through the crossing in a common local frame. There are no reflecting walls. We restrict the ceiling argument below to exactly one crossing with equal and opposite local velocities and time-reflected radial histories.

**Result in this model.** The supremum of exterior compactness at the crossing in this subclass lies in $[0.900775,0.91]$. The upper endpoint itself is excluded as a crossing value. The precise supremum is unknown here.

## 1. The one-shell benchmark

Use the junction and conservation equations in [Eqs. (11)–(15) of the transparent-shell model](https://arxiv.org/pdf/1807.05190#page=3), specialized to zero charge and zero cosmological constant. Surface energy conservation gives $4\pi r^2\sigma=a/r$ with $a>0$ of dimension length squared. If the interior and exterior Schwarzschild masses are $m _ -,m _ +$, the junction equation and its resolved form are

$$
\sqrt{\dot r^2+1-2m _ -/r}-\sqrt{\dot r^2+1-2m _ +/r}=\frac{a}{r^2},
\qquad
\sqrt{\dot r^2+1-2m _ \mp/r}=\frac{(m _ +-m _ -)r}{a}\ \pm\frac{a}{2r^2}.
$$

Here the upper sign on the right goes with the interior mass. Both square roots must remain nonnegative. A dot means derivative with respect to the shell's proper time.

For one shell with flat center and exterior mass $M$, the inward orbit arriving from infinity turns at the larger root of $Mr/a+a/(2r^2)=1$ if $a>27M^2/8$. This follows by minimizing the left side. At the outer root the derivative is positive, so $a/r^2<2/3$ and $2M/r=1-(1-a/r^2)^2<8/9$. Equality is the critical double root. This explains why it was tempting to extend the static value to a dynamical encounter.

## 2. Junction data at the crossing

Normalize the crossing radius to 1. Let $0<z<1$, $x=(1-z)/2$ and $0<a<x$. Write

$$
\gamma=x/a,\quad s=\sqrt{\gamma^2-1},\quad
m=x-a^2/2,\quad M=(1-z^2)/2.
$$

In an orthonormal frame of the flat central wedge, use future velocities $(\gamma,\pm s)$ and their outward normals $(\pm s,\gamma)$. Across either shell the vector $\nabla r$ jumps by $-a$ times its normal, directly from the first junction equation and the continuity of the tangential derivative on each shell segment. Starting with $(0,1)$ gives the two intermediate gradients $(\mp as,1-x)$ and the exterior gradient $(0,z)$. Their squared norms are $1-2m$ and $1-2M$. Both intermediate wedges therefore have the same Schwarzschild mass $m$, although the shells exchange places. The inner and outer segments have speed magnitudes $s$ and $zs$ in the areal radius. Continuity of the four-velocity does not imply continuity of this derivative across the other shell. The program separately checks [the transparent collision formula, Eq. (29)](https://arxiv.org/pdf/1807.05190#page=6) with the approaching signs.

After the crossing the outer shell expands, the inner one contracts and must turn. The past is obtained by time reflection with labels exchanged. Put $k=m/a$, $b=(M-m)/a$ and $h=1-2m/r$. On the intermediate Schwarzschild side let

$$
u_i=kr-\frac{a}{2r^2},\qquad u_o=br+\frac{a}{2r^2},\qquad
F_j=u_j^2-h=\dot r_j^2.
$$

## 3. An escaping pair at 0.900775

Set $a=3/10$, $z=63/200$. Then $m=119/400$, $M=36031/80000$. At the crossing,

$$
2M=\frac{36031}{40000}=\frac89+\frac{4279}{360000}.
$$

The larger inner turning root $r_b$ lies in $(0.6974226,0.6974227)$. It is the root of $kr^3-r^2+a/2=0$ on the increasing branch. The inner compactness stays below 0.854. In the outer region $r\ge1$ the exterior compactness stays below 1. The unsquared junction signs are positive on these branches. In particular $kr_b^3>a$ and $b>a/2$.

**Why a second encounter matters.** Passing the radial potential barrier alone would not ensure escape. The inner shell might catch the outer one. In the common intermediate Schwarzschild time, each outgoing flight has derivative $u_j/(h\sqrt{F_j})$ with respect to radius. Subtracting the outgoing null time derivative $1/h$ leaves the positive quantity $1/[\sqrt{F_j}(u_j+\sqrt{F_j})]$. A sufficient condition for no second meeting is

$$
\underbrace{2\int _ {r_b}^1\frac{u_i}{h\sqrt{F_i}}\thinspace dr} _ {\text{inner round trip}}
>
\underbrace{\int_1^\infty \frac{dr}{\sqrt{F_o}(u_o+\sqrt{F_o})}} _ {\text{outer delay above a null ray}} .
$$

Everywhere beyond 1, even a null ray leaving at the end of the inner round trip arrives after the outer shell. The inner shell is slower than that ray.

**Exact comparison.** For the right integral set $y=1/r$. Its integrand in $y$ is $1/[\sqrt P(U+\sqrt P)]$ where $P=b^2-y^2+(m+M)y^3+a^2y^6/4$ and $U=b+ay^3/2$. On each cell use its left endpoint for the positive powers with positive coefficients and its right endpoint for the negative term. The resulting lower bound for $P$ is strictly positive on all cells. This also checks escape of the outer branch.

For the left integral set $r=r_b+(1-r_b)t^2$ and factor

$$
F_i=(r-r_b)\thinspace[k(r^2+rr_b+r_b^2)-(r+r_b)]\thinspace[kr^3+r^2+a/2]/r^4.
$$

Cancel the square root at the lower endpoint. Each denominator factor increases with its arguments on the bracket used. The program bounds the numerator from below and the denominator from above, enclosing $r_b$ by rational bisection. Square roots are rounded outwards by integer arithmetic.

With 4,096 cells on each interval the round trip exceeds 7.83 and the outer delay is below 6.60. Their difference exceeds 1.23 in units of the crossing radius divided by light speed. These are one-sided inequalities. The shells reach arbitrarily large radius on both ends of the solution. This calculation makes no claim of geodesic completeness across distributional matter in the smooth sense.

## 4. Why the same family cannot reach 0.91

Suppose instead $2M\ge 0.91$, hence $z\le3/10$ and $7/20\le x<1/2$. Write $d=x-a$. Inner escape requires $a>27m^2/8$. It follows that $d<d_0=21/500$. Indeed $27m^2/8-a$ increases with $d$ at fixed $x$. At $d=d_0$ it is positive already at $x=7/20$ and has positive derivative in $x$ throughout. The derivative is $(27/4)m(1-x+d_0)-1$, bounded below by replacing $m$ by its left endpoint and $1-x+d_0$ by $1/2+d_0$.

Now test outer escape at $r=6/5$. Put $p=7/20$ and $q=(r-r^{-2})/2$. The exterior square root would have to equal

$$
br-a/(2r^2)=rz\thinspace x/(x-d)+q(x-d)
\le rz\thinspace p/(p-d)+q((1-z)/2-d).
$$

The right side is convex in $d$, so its maximum occurs at $0$ or $d_0$. At each endpoint it is positive and affine in $z$. Its square minus $1-(1-z^2)/r$ is convex in $z$ because the squared slope exceeds $1/r$. At all four corners the difference is strictly negative, as checked by rational arithmetic. The exterior square root would be smaller than the value required even for zero velocity. Escape to infinity along this branch is impossible.

The obstruction is physical within the model. Sufficient angular support for the inner shell to turn leaves the outer shell unable to cross its own barrier. More shells, a later collision or a smooth spread of angular momenta can invalidate this two-body reduction.

## Reproduction

Run from the root with Python 3.10 or later. No third-party dependencies are required.

~~~sh
python3 -I checks/gravity/shells.py
~~~

[Program](../checks/gravity/shells.py) · [Recorded bounds](../checks/gravity/shells.txt) · [Main question](03-gravity.md)

The check verifies arithmetic and signs used in the argument. It cannot validate the physical crossing prescription, justify a smooth limit, or settle the conjecture.
