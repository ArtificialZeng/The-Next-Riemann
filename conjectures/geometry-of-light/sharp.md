# A single derivative controls all crossing light in a scalar-flat conformal diamond

**Working theorem, pending independent review.** In the [local conformally flat spherical model](scalar-flat.md), assume zero scalar curvature, smooth positive conformal factor, regular center and $T _ {uu},T _ {vv}\ge0$. Normalize the increasing function $f$ by $f(0)=0$, $f(1/2)=1/2$, $f(1)=1$ as in [the stress calculation](no-tension.md). Write $h=f^{-1}$ and $m=h'(1/2)$. The letter $m$ in this note denotes a derivative, **not** a gravitational mass.

There are numerical constants $0<c<C<\infty$ such that

$$
\boxed{\quad c\thinspace f'(1/2)\le\mathcal I\le C\thinspace f'(1/2).\quad}
$$

In particular one derivative in this **specified gauge** detects all possible divergent families. Once the two end values of $f$ have been fixed the remaining fractional linear freedom is removed by the midpoint condition. Reflection exchanges the cones and preserves the derivative. The normalized waist area is fixed while the physical conformal factor at the central midpoint is $f'(1/2)=1/m$.

**A geometric formulation using only three spheres.** Let $F=|\nabla r|^2=1-2M/r$ with $M$ the Misner–Sharp mass. Read $F _ {\ast}$ at the waist and $F _ -,F _ +$ at the two cuts where the areal radius is **half** its waist value. Then

$$
\boxed{\displaystyle f'(1/2)=\sqrt{\frac{F _ -F _ +}{F _ {\ast}}},\qquad
\mathcal I\asymp\sqrt{\frac{F _ -F _ +}{F _ {\ast}}}.}
$$

Indeed the cuts in inverse coordinates $(A,B)$ are $(0,1/2)$ and $(1/2,1)$. The secants of $h$ on both half intervals and on $[0,1]$ all have slope one. Thus $F _ -=1/(h'(0)m)$, $F _ +=1/(mh'(1))$, $F _ {\ast}=1/(h'(0)h'(1))$. This is a comparison up to two universal multiplicative constants. It does not reconstruct the exact integral from three data. For [the hyperbolic tangent family](tension.md), the ratio under the square root gives $(k/2)\coth(k/2)$ after taking the root, as required.

Impose also $\sqrt{T _ {uu}T _ {vv}}\ge\kappa T _ {uv}$ with $0<\kappa\le1$. The supremum over this local class satisfies

$$
\boxed{\qquad c_1/\kappa\le\sup\mathcal I\le C_1/\kappa.\qquad}
$$

The constants are absolute. This determines the order, without determining the optimal coefficient. A fixed margin is enough to control the integral even as $F$ approaches zero. The growing examples have tension and do not belong to the Einstein–Vlasov class of [04](04-rays.md).

## 1. Concavity on the inverse interval

The radial equations give $F\le1$ since $F_B\le0$ and $F(A,A)=1$. Put $G=(h')^{-1/2}$. Then

$$
S(A,B)=(B-A)\sqrt{F(A,B)}=G(A)G(B)\int_A^B G(t)^{-2}\thinspace dt .
$$

For fixed $A$ this function has initial value zero, slope one and $S _ {BB}=(G''(B)/G(B))S$. The coefficient of $(B-A)^3$ in $S$ at $B=A$ is $G''(A)/(6G(A))$. Hence $S\le B-A$ implies $G''\le0$. Two consequences are

$$
G(t)\le 2G(1/2),\qquad
h(b)-h(a)\le\frac{b-a}{G(a)G(b)} .
$$

The first follows by interpolation to the farther endpoint and positivity. The second integrates the reciprocal square of the chord. Thus $h'\ge m/4$, $m\le4$ and $f'\le4/m$ everywhere.

## 2. Upper bound from the more expensive end

Use the notation of [the explicit ray calculation](tension.md), with $z=X\cdot n$, $b=|X|^2-z^2$, $X=2x$ on the flat central section. For each sign take $a=1\pm z$, $q=(a^2+b)/(2a)$. The corresponding cost is

$$
w=\frac{a}{2q}\thinspace P(q),\qquad P(q)=\frac{q^2}{f(q)^3}\int_0^q\frac{f(s)^2}{s^2}\thinspace ds
$$

with $1-f(1-s)$ replacing $f(s)$ for the opposite cone. This reflected function obeys all the same derivative and normalization bounds. Choose the sign with $a=1+|z|$. Then $a/(2q)\ge1/2$ and $q-1/2\ge |z|/2+b/4$. On $[1/2-m/16,1/2]$ the derivative estimate gives $f\ge1/4$. On $[1/2,q]$ we have $f\ge1/2$. Therefore

$$
P(q)\ge\frac14\left(\frac{m}{256}+\frac{q-1/2}{4}\right),\qquad
W\ge\frac{m+|z|+b}{2048}.
$$

The flat covector volume for these two variables is $(\pi^2/2)\thinspace dz\thinspace db$. Extending the integral to $z\in\mathbb R$, $b\ge0$ gives

$$
\mathcal I\le\frac{\pi^2\thinspace 2048^3}{2}\int _ {\mathbb R}\int_0^\infty\frac{db\thinspace dz}{(m+|z|+b)^3}
=\frac{\pi^2\thinspace 2048^3}{2m}.
$$

Accounting for the two independent narrow directions of a low-cost ray is essential here.

## 3. A matching set of rays for every profile

For $t=f(s)$ with $s\le1/4$, the chord bound on $[t,1/2]$ gives $G(t)\le2\sqrt m$. Consequently $f'(s)\le4m$ there. For $1/4<s<1/2$, the bound $G(t)\ge2t/\sqrt m$ and the same chord estimate give $f(s)\le m/(4(1/2-s))$. For either cone and $1/2\le q\le1/2+m/64$ it follows that

$$
\int_0^q(f(s)/s)^2\thinspace ds
\le4m^2+16\int_0^\infty\min(1,m^2/(16t^2))\thinspace dt+4m/64
\le25m .
$$

Thus $P(q)\le200m$. Set $\lambda=m/64\le1/16$. The rectangle $|z|\le\lambda/8$, $\lambda/2\le b\le\lambda$ lies inside the section. For both signs the formula for $q$ gives $1/2\le q\le1/2+\lambda$. Each factor $a/(2q)\le1$. The volume of this set is $\pi^2\lambda^2/16$, and $W\le400m$ on it. Hence

$$
\mathcal I\ge \frac{\pi^2}{16\cdot64^2\cdot400^3\thinspace m}.
$$

This completes the first assertion. No comparison of two divergent integrals or numerical extrapolation was used.

## 4. The pressure margin bounds the midpoint derivative

Put $a=f(1/4)$, $b=1-f(3/4)$. The bounds in §3 imply $a,b\le m$. Also $a,b\le1/4$ by the comparison with the identity in [Step 2](no-tension.md). On $[0,a]\times[1-b,1]$ the nested interval estimate gives $F\ge\kappa\sqrt{A(1-B)}$. Evaluating the kernel on this one rectangle gives

$$
\log(9/8)=\int_0^a\int _ {1-b}^1\frac{dB\thinspace dA}{F(A,B)(B-A)^2}
\le\frac{16\sqrt{ab}}{\kappa}\le\frac{16m}{\kappa}.
$$

The logarithm follows from $h(a)=1/4$, $h(1-b)=3/4$. We have proved the uniform upper bound of order $\kappa^{-1}$.

## 5. A smooth family attaining that order

For $0<\epsilon\le1/2$ put

$$
g(t)=\epsilon+t(1-t),\qquad
Z=\int_0^1g(t)^{-2}dt,\qquad h(t)=Z^{-1}\int_0^t g(s)^{-2}ds .
$$

Here $G=\sqrt Z\thinspace g$ and the normalization is automatic. This is a smooth positive profile extending past the endpoints for every fixed $\epsilon$. Since $g(t)\le\epsilon+t$ on $[0,\epsilon]$, $Z\ge1/(2\epsilon)$ and $m\le32\epsilon$. Sections 1–3 will give $\mathcal I\ge c/(32\epsilon)$ once we check the stress.

For $A<B$ put $L=B-A$, $H=g(A)+g(B)+L^2$. The function $S$ obeys the same ODE from either end with $G''/G=-V$, $V=2/g$. It is positive by its integral formula. Integrating the derivative of $(t-A)S_t(A,t)-S(A,t)$ and its reflected partner gives

$$
-\partial_B\sqrt F=J_B/L^2,\quad
J_B=\int_A^B(t-A)V(t)S(A,t)\thinspace dt,\qquad
\partial_A\sqrt F=J_A/L^2,\quad
J_A=\int_A^B(B-t)V(t)S(t,B)\thinspace dt .
$$

In particular both null diagonals are positive and $0<F<1$ off the diagonal. From [the stress equations](no-tension.md),

$$
\frac{\sqrt{T _ {AA}T _ {BB}}}{T _ {AB}}
=\frac{2\sqrt F\sqrt{J_AJ_B}}{L(1-F)} .
$$

The following estimates hold on the **entire** triangle.

* On an interval of length $L$ the quadratic $g$ equals its chord plus $(t-A)(B-t)$. The ratio of this excess to the chord is at most $L^2/(g(A)+g(B))$, by writing $t=A+xL$ and using $x(1-x)\le\min(x,1-x)$. Integrating the inverse square gives $\sqrt F\ge(1-L^2/H)^2$. Hence $1-F\le4L^2/H$.
* For $t$ in the middle third of $[A,B]$, $g(t)\ge(t-A)(B-t)\ge2L^2/9$ and $g(t)\le H$. On $[A,t]$ the ratio of excess to chord is at most $(t-A)^2/g(t)\le2$. Thus $S(A,t)\ge(t-A)/9$ by the same chord integral. Similarly $S(t,B)\ge(B-t)/9$. Integrating just this third yields $J_A,J_B\ge2L^3/(243H)$.
* Since $|g'|\le1$, integrating $1/(g(A)+t-A)^2$ gives $\sqrt F\ge g(B)/(g(A)+L)\ge\epsilon/2$.

Together these estimates give a pointwise stress ratio at least $\epsilon/486$. Continuity extends the component inequality to the axis. The positive null diagonals and mixed term also imply the dominant energy condition by [the rest-frame calculation](tension.md). For $0<\kappa\le1/972$ take $\epsilon=486\kappa$. For larger $\kappa\le1$ flat space supplies a fixed positive lower bound, sufficient after reducing the absolute constant. This proves the matching order for the local class.

## 6. A limit with no adjustable parameter

For the quadratic family above there is even a finite positive limit of $m\mathcal I$ as $\epsilon\downarrow0$. Write $\phi _ \epsilon(y)=f(1/2+my)$ on its natural domain. Since

$$
\frac{h(t)-1/2}{m}=\int _ {1/2}^t\frac{g(1/2)^2}{g(s)^2}\thinspace ds,
$$

the profiles converge on compact sets to the inverse $\phi$ of $t\mapsto\int _ {1/2}^t[16s^2(1-s)^2]^{-1}ds$. This map covers the real line. At $q=1/2+my$ the rescaled price $P(q)/m$ tends to

$$
p(y)=\frac{\int _ {-\infty}^y\phi(t)^2\thinspace dt}{\phi(y)^3}
=\frac{1}{16\phi(y)^2(1-\phi(y))}.
$$

Indeed §3 gives an $O(m^2)$ integral below $1/4$, and on $[1/4,1/2]$ the rescaled squared profile is bounded by $\min(1,1/(16t^2))$. This justifies the limit at the negative tail. The final expression follows by changing variables to $\phi(t)$.

Scale $z=mZ_0$, $b=mB_0$. The normalized integrand for $m\mathcal I$ is bounded by a multiple of $(1+|Z_0|+B_0)^{-3}$ on the half-plane by §2, extending it by zero outside the section. Both flat angular factors approach one. Use dominated convergence and then set $a=\phi((B_0+Z_0)/2)$ and $b'=\phi((B_0-Z_0)/2)$. Symmetry gives $a+b'\ge1$, so the limiting expression is

$$
\lim _ {\epsilon\downarrow0}m\mathcal I
=16\pi^2\int _ {0<a,b'<1,\ a+b'\ge1}
\frac{a^4(b')^4(1-a)(1-b')}{[a^2(1-a)+(b')^2(1-b')]^3}\thinspace da\thinspace db' .
$$

The positive integral exists by the preceding domination argument. [Numerical checks](sharp_check.py) compare a direct finite-profile evaluation with this limiting integral. The limiting coefficient here belongs to one profile family. It need not be optimal over all allowed profiles.

## Reproduction in a different coordinate system

Let $x=q _ -$, $y=q _ +$ be the two normalized flat intersection distances in §2. For both cones with the same symmetric profile, the crossing triangle is $0<x,y<1$, $x+y\ge1$. Inverting the two ray equations gives

$$
z=\frac{y-x}{2-x-y},\qquad b=\frac{4(1-x)(1-y)(x+y-1)}{(2-x-y)^2}.
$$

The absolute Jacobian is $8(1-x)(1-y)/(2-x-y)^3$. The same denominator cancels against the inverse cube of the total cost. Hence

$$
\mathcal I=4\pi^2\int _ {x+y\ge1}\frac{(1-x)(1-y)\thinspace dx\thinspace dy}
{[(1-y)P(x)/x+(1-x)P(y)/y]^3}
$$

over that triangle. [The script](sharp_check.py) sets $x=h(a),y=h(b')$, so the domain is unchanged by reflection symmetry. It uses a closed primitive for $h$ and integrates the price separately before quadrature. The two corners $(1,0),(0,1)$ require care. Direct triangular quadrature with 96 and 160 nodes differed by about $1.7\times10^{-5}$ for the limiting integral. Splitting the upper square from the two wings and resolving $1-b'$ on scale $a^2$ in the wing $a<1/2$ removes that discrepancy. The numerical estimate of the limit is about $19.72378$. See [the reproducible record](sharp_checks.txt). Agreement between quadratures gives no rigorous error bound.

## What remains

With a genuine massless gas one always has $\kappa=1$ by Cauchy–Schwarz. A general spherical spacetime need not have a conformal Minkowski chart. The proof needs a single positive concave function representing the two-boundary geometry and straight light paths in that chart. Neither feature follows from spherical symmetry. A next test is the amount of signed [Weyl curvature](pressure.md) this conclusion can tolerate. The statement above makes no assertion of priority.
