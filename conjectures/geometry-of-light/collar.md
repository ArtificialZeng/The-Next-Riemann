# A one-cone bound without spherical symmetry

**Working theorem for [04](04-rays.md), 18 December 2026.** Suppose a family admits the uniform neighborhood of one cone specified below. An integrated test on the area of that cone implies a uniform bound on $\mathcal I$. A separate sufficient condition uses a lower bound on logarithmic area growth. There is no assumption of an axial Killing field, a common lens map, or an absence of internal caustics away from this neighborhood. The neighborhood assumptions are substantive and have not been deduced from the assumptions of 04.

The argument controls only near-tangent rays by following them. The others are paid for at entry. This separates the price of a sharp change of angle from the number of directions it can affect.

## 1. Normalization and hypotheses

Use a constant change of length scale to make the waist area $4\pi$. On the lower boundary use $v=s/s _ {\ast}(x)$ affine along each generator, $0<v\le1$, with labels $x$ on the waist. Write

$$
dA_v=j(v,x)^2\thinspace dA _ {\ast}(x),\qquad g=\partial _ {\log v}\log j .
$$

Here $j$ is the ratio $j/j _ {\ast}$ of the original notation. Thus $j(1,x)=1$ and the lower boundary cost is $(v/j)|p\cdot\partial_v|$. Nonnegative expansion and null convergence give $0\le g\le1$ and $v\le j\le1$. Use the time reversal if the other boundary is preferred.

Shoot transverse future null geodesics inward, affine coordinate $u$, normalized by $\partial_u\cdot\partial_v=-1$ on the cone. In Gaussian null coordinates write

$$
ds^2=-2\thinspace du\thinspace dv+H\thinspace dv^2+
  \gamma _ {AB}(dx^A+\beta^A dv)(dx^B+\beta^B dv).
$$

The boundary $u=0$ has $\beta=0$, $H=H_u=0$ there, the last relation by affinity. See [Rácz, §2, Eq. (2.2)](https://arxiv.org/pdf/0803.0648#page=7) for the coordinate construction. Labels can be in overlapping charts. All norms below use the screen metric $\gamma(u,v)$, with operator norm for endomorphisms. Extend $j,g$ independently of $u$.

Assume constants $C\ge1$, $0<d_0\le1$ common to the family. The chart must cover

$$
0<v\le1,\qquad 0\le d:=vu/j(v,x)^2\le d_0
$$

on the inside of the diamond, with $v=1$ the open exit cone there. The transverse nulls at $v=1$ are its future generators toward the upper tip. In particular the affine distance from the waist to that tip in this normalization is at least $d_0$. No uniform coordinate neighborhood of the lower vertex is assumed beyond this variable depth. A fixed diamond can have constants depending on it. The theorem requires common ones.

Set $S=\gamma^{-1}(\partial_v-\mathcal L _ \beta)\gamma/2$ and let $\sigma(v,x)$ be the magnitude of an eigenvalue of the trace-free part of $v S(0,v,x)$ on the boundary. This endomorphism has eigenvalues $g\pm\sigma$. Require throughout the chart

```math
\begin{aligned}
 |H|&\le C(j/v)^2d^2,& |H_u|&\le C d/v,&
 |\nabla H|&\le Cj d^2/v^2,\\
 |\beta|&\le Cjd/v,& |\partial_u\beta|&\le C/j,&
 |\gamma^{-1}\partial_u\gamma|&\le Cv/j^2,\\
 j(|\nabla\log j|+|\nabla g|)&\le C,&
 v\lambda_{\min}(S)&\ge g-\sigma-Cd .
\end{aligned} \tag{1}
```

Spatial gradients are on a fixed $(u,v)$ screen. In the last line $g,\sigma$ refer to the point with the *same labels on the cone*. One can replace that last eigenvalue condition by the stronger matrix comparison after identifying the screen metrics. There is no pointwise ceiling on the boundary shear in (1).

### Two sufficient tests

Under (1) either of the following, with common constants, suffices.

* **Integrated area test**

$$
\boxed{\displaystyle \int_B\int_0^1 (j/v)^{5/2}j^3\thinspace\frac{dv}{v}\thinspace dA _ {\ast} \le M.} \tag{2}
$$

Then $\mathcal I\le C_1(C,d_0)M$. This permits variation among directions as well as along a generator.
* **Uniform expansion test**

$$
\boxed{\displaystyle g\ge a > a_c=\frac{16+2\sqrt{11}}{53}=0.42704244\ldots .} \tag{3}
$$

Then $\mathcal I\le C_2(C,d_0,a)$. No extra integral test is needed. For zero boundary shear the sufficient threshold falls to $a>2/7$.

These are exponents of proofs. No physical transition is asserted. In particular the strict inequalities at the two thresholds should be retained.

## 2. How a grazing ray departs from a generator

Parameterize a future null ray by $v$ and write $e=dv/d\xi>0$ in affine parameter $\xi$, $\zeta=dx/dv+\beta$, $l=|\zeta|$, $n=\zeta/l$ where defined. Normalize $e=1$ at entry $v_0$. Rays tangent to a $v$ level have zero measure, and the estimates will preserve $e>0$ for all rays followed to exit. The null condition and the equation for $p_u=-e$ give

$$
u'=\tfrac12(H+l^2),\qquad
(\log e)'=-\tfrac12(H_u+2\langle\partial_u\beta,\zeta\rangle+
                       (\partial_u\gamma)(\zeta,\zeta)).
$$

A prime in this section is $d/dv$ along the ray. Set $h=|p_A| _ {\gamma^{-1}}=el$. Then

$$
(\log h)'=-\langle S n,n\rangle-\tfrac12u'(\partial_u\gamma)(n,n)
                         +\frac{d_x H(n)}{2l}. \tag{4}
$$

For clarity, $p_A=e\gamma _ {AB}\zeta^B$ and

$$
p_A'=\tfrac e2\big(\partial_AH+(\partial_A\gamma)(\zeta,\zeta)
                        +2\langle\zeta,\partial_A\beta\rangle\big).
$$

Differentiate $h^2=\gamma^{AB}p_Ap_B$. The derivatives of $\gamma$ in the direction $\zeta$ cancel. The derivatives in the direction $\beta$ and of $\beta$ combine into the Lie derivative in $S$. Formula (4) can be used after multiplication by $l$ even at a zero, by the norm inequality almost everywhere.

Use logarithmic time $t=\log(v/v_0)$, dots for derivatives along the ray, $L=vl/j$ and $Y=L+d$. Here $L$ measures a slope and is unrelated to conserved angular momentum in the spherical calculations. Throughout $Y\le1$, (1) gives, with constants depending only on $C$,

$$
|\dot{\log e}|+|\dot{\log j}-g|+
 |\dot g-\partial _ {\log v}g|\le C_3Y,\qquad
 |v u'|\le C_3(j^2/v)(L^2+d^2).
$$

For example $|v x'|\le j(L+Cd)$. Thus we have explicitly paid for the ray moving between generators. Equations (1) and (4) imply

$$
\dot L\le(1-2g+\sigma)L+C_4Y^2,\qquad
\dot d\le(1-2g)d+C_4Y^2 .
$$

For the angular derivative of $H$, the factor $1/l$ cancels against $L$, leaving at most $C d^2/2$. The depth equation uses $d=vu/j^2$, with zero initial depth. Using $d$ itself in $Y$ keeps the driving term $L^2$ quadratic. In particular

$$
\dot Y\le(1-2g+\sigma)Y+C_5Y^2. \tag{5}
$$

## 3. Paying for the narrow direction by the area loss

The twist-free null Raychaudhuri equation on $u=0$ gives

$$
\partial _ {\log v}g=g(1-g)-\sigma^2-\tfrac12 v^2\mathrm{Ric} _ {vv}.
$$

The shear convention here uses the two eigenvalues $\pm\sigma$, so their squared sum is $2\sigma^2$. See the [optical scalar equations](https://arxiv.org/pdf/1309.6540#page=2). Since $\mathrm{Ric} _ {vv}\ge0$, the inequality $\sigma\le\lambda\sigma^2+1/(4\lambda)$ and the drift estimate for $g$ show that $Z=Y e^{\lambda g}$ satisfies

$$
\dot Z\le f _ \lambda(g)Z+C _ \lambda Z^2,\qquad
f _ \lambda(g)=1-2g+\lambda g(1-g)+1/(4\lambda),\quad \lambda>0. \tag{6}
$$

All constants in (6) are uniform in the choice of generator. This is the step that would fail if the derivative at fixed label were silently identified with the derivative on a moving ray.

We need both a supremum and a time integral of $Z$ to be small. If $G(t)=\int_0^t f _ \lambda(g)\thinspace dt'$, comparison gives

$$
Z(t)\le\frac{Z(0)e^{G(t)}}{1-C _ \lambda Z(0)\int_0^t e^{G(b)}\thinspace db}
$$

as long as the denominator is positive. The bounds are applied up to a possible first failure of $Y<\min(1,d_0/2)$ or $\int_0^tY\thinspace dt'<1$. With sufficiently small starting value both conditions improve strictly. By compactness on each interval $v_0\le v\le1$ and the bound on $\log e$, the ray then reaches $v=1$ in the chart. It cannot leave through $u=0$ after entry. For instance $u'\ge-C(v)u^2$ on this interval, and $u'>0$ at non-tangent entry.

**Proof for (2).** With $\lambda=5/4$ an exact completion of the square gives

$$
f _ {5/4}(g)=\frac54(1-g)-\frac{(5g-1)^2}{20}.
$$

Let $A(t)=\tfrac54\int_0^t(1-g)\thinspace dt'$ and $D(t)=\int_0^t(5g-1)^2/20\thinspace dt'$. These functions are nondecreasing, $G=A-D$, and

$$
A(t)\le \tfrac54\log(j_0/v_0)+C_6
$$

on the bootstrap interval by $j\ge v$ and the bound on $\dot{\log j}-g$. Moreover $\dot A+\dot D$ has a strictly positive minimum on $[0,1]$ as a function of $g$. For any terminal time $T$ in this interval,

$$
\int_0^T e^{A-D}dt
\le C_7 e^{A(T)}\int_0^T
 \big(e^{A-A(T)}\dot A+e^{-D}\dot D\big)dt
\le 2 C_7 e^{A(T)} .
$$

The supremum of $e^G$ is at most $e^{A(T)}$ too. Consequently taking

$$
L_0\le b(v_0,x_0)=\varepsilon (v_0/j_0)^{5/4} \tag{7}
$$

with a uniform, sufficiently small $\varepsilon>0$ closes the argument. There is no factor $\log(1/v_0)$ in this aperture.

**Proof for (3).** It suffices to consider $a_c<a\le1/2$ by decreasing a larger lower bound. Take $\lambda=1/(2\sqrt{a(1-a)})$. On $[a,1]$ one has $f _ \lambda'\le-2+\lambda(1-2a)<0$. Therefore

$$
f _ \lambda(g)\le k(a)=1-2a+\sqrt{a(1-a)} .
$$

Here $k(a)>0$. The two estimates on the exponential now cost at most $(1+1/k(a))v_0^{-k(a)}$. Thus the allowable aperture is $b=\varepsilon v_0^{k(a)}$. In the shear-free case (5) alone works with $k=1-2a$ for $2/7<a<1/2$ and a reduced $a$ if necessary.

## 4. Counting the directions

The future exit generator is $\partial_u$ in this collar. For $L_0\le b$, the exit contribution with the chosen entry normalization is at least $(d_0/2)e _ {\rm exit}\ge c>0$. Indeed the remaining affine distance to the tip is at least $d_0-u$, the factor $j _ {\ast}/j _ {\rm exit}$ is at least one, and $\int Y\thinspace dt$ bounds the change in $\log e$.

At entry use the null frame $\partial_v,\partial_u$ with inner product $-1$. Write $p=e(\partial_v+\zeta+l^2\partial_u/2)$. The invariant momentum measure equals $e\thinspace de\thinspace d^2\zeta$ since it is $de\thinspace d^2p _ \perp/e$. The flux factor is $el^2/2$. Integrating $3e^2de$ up to the unit total cost and using $dA_v=j^2dA _ {\ast}$ gives, in each angle of $\zeta$, the integral

$$
j^2\thinspace dv\thinspace dA _ {\ast} \int_0^\infty\frac{l^3\thinspace dl/2}{[(v/j)l^2/2+w _ +(l)]^3},
$$

where $w _ +$ denotes the exit cost for $e _ {\rm entry}=1$. All the geometry is evaluated at entry unless indicated.

For $l\le jb/v$ use $w _ +\ge c$. Extending the integral with that lower bound to infinity gives $j^4/(2cv^2)$ including the $j^2$ factor. For $l>jb/v$ discard the exit cost, giving $2j^3/(v b^2)$. Choose $\varepsilon\le1$, so $b^2\le v/j$ in (7). In (3), $j\le v^a$ and $2k(a)\ge1-a$ for $a_c<a\le1/2$. In the zero-shear case with $a>1/3$, use the two terms separately or reduce $a$ into $(2/7,1/3]$. Thus the full result is bounded by a uniform multiple of

$$
\int_B\int_0^1 j^3 b^{-2}\thinspace\frac{dv}{v}\thinspace dA _ {\ast} . \tag{8}
$$

This is (2) times $\varepsilon^{-2}$ in the first proof. In the second it converges for $3a>2k(a)$, which gives the larger root of $53a^2-32a+4=0$ as the strict threshold. Without shear the condition is $3a>2(1-2a)$. This finishes both proofs.

## 5. What this changes

The [spherical argument](cone-test.md) uses a different set of hypotheses and works without (1) in its class. In spherical symmetry with $g$ bounded below, (8) recovers its elementary threshold. The area test (2) can tolerate exceptional directions with worse profiles. The exponent $5/4$ is the least $p$ for which $1-2g+\sqrt{g(1-g)}\le p(1-g)$ for all $0\le g\le1$, with equality at $g=1/5$. This makes it efficient for a bound depending only on integrated area loss. It does not prove optimality for the physical problem.

Uniform control of an inward null neighborhood remains an additional assumption. Equations on a single cone do not give all the transverse and angular estimates in (1) by the argument here. The next test is to vary the allowed depth with direction or to obtain it from an interior curvature flux. A separate [model calculation](collar-models.md) evaluates the hypotheses and shows how to recover an explicit class with nonzero shear.

[Symbolic checks](propagation_check.py) · [record](propagation_checks.txt)
