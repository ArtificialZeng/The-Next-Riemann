# A regular inhomogeneous model with an exact one-variable reduction

**Working result.** In a diamond globally represented by a smooth spherical conformal factor times Minkowski space, assume scalar curvature zero and $0<\delta\le |\nabla r|^2=F\le1$ on its two boundary cones. Then the two-end phase volume of [04](04-rays.md) has a uniform bound. No sign on the remaining stress components is needed. This is a local comparison theorem. A general spherical spacetime need not admit such a conformally flat representation.

## A coordinate choice that removes pure redshift

Use Minkowski null parameters $u=t-\rho$, $v=t+\rho$ with $0\le u\le v\le1$ and metric $\Omega^2(-du\thinspace dv+\rho^2 d\omega^2)$. The tips are the diagonal endpoints. In four dimensions scalar flatness is $\Box _ \eta\Omega=0$, so the regular radial wave equation gives

$$
\Omega=\frac{f(v)-f(u)}{v-u},\qquad r=\frac{f(v)-f(u)}2,\qquad
F=\frac{f'(u) f'(v)}{\Omega^2}.
$$

Smooth positivity gives $f'>0$. By choice of origin and constant metric scale take $f(0)=0$, $f(1)=1$. The phase volume is invariant under constant metric rescaling since lengths, including the unit-frequency cost, scale together.

A simultaneous change $(u,v)\mapsto(h(u),h(v))$ by an increasing fractional linear bijection of the interval preserves this representation. Indeed $h(v)-h(u)=(v-u)\sqrt{h'(u)h'(v)}$. In the new coordinates $f$ becomes $f\circ h^{-1}$. Use $h(x)=cx/(1+(c-1)x)$ with $c=\sqrt{f'(0)/f'(1)}$ to obtain equal endpoint derivatives $f'(0)=f'(1)=b$ in the new chart. Thus $b^2=F(0,1)\ge\delta$.

At every $0<x<1$, the inequalities on the two boundary cones give

$$
b f'(x)\ge\delta\max\lbrace (f(x)/x)^2,((1-f(x))/(1-x))^2\rbrace \ge\delta .
$$

If also $F\le1$ at the waist then $b\le1$, and $f'\ge\delta$. A stronger observation dispenses with any upper bound on $F$ in the interior once a common upper bound on $b$ is specified.

## Controlling the opposite inequality

Assume now $\delta\le F\le1$ **on the two cones**, as in the nonnegative-mass class. The upper inequalities give

$$
b f'(x)\le\min\lbrace (f(x)/x)^2,((1-f(x))/(1-x))^2\rbrace \le1 .
$$

The two quotients have weighted mean 1. Consequently $\delta/b\le f'\le1/b$ and every secant slope, in particular $\Omega$, obeys the same bounds throughout the diamond. Only the boundary values of $F$ were used.

## Phase-volume bound

Use crossing covectors of unit flat frequency on the central slice. Their homogeneous measure is precisely the flat measure since the spatial covector coordinates are unchanged. Equivalently, the physical volume factor $\Omega^3$ cancels the frequency factor $\Omega^{-3}$. For either cone write $l$ for flat affine distance from the tip and $l _ {\ast}=1/2$. With $s=\int_0^l\Omega^2\thinspace d\tilde l$, $j=\Omega l$, and $\Omega _ {\ast}=1$, the ratio of the curved endpoint weight to its flat corrected counterpart is

$$
\frac{s}{l\Omega(l)^3}\ \ge\ (\delta/b)^2 b^3=\delta^2 b\ge\delta^{5/2}.
$$

This uses the conformally transported photon tangent $\Omega^{-2}p _ {\rm flat}$ and the same scaling of the boundary generator. Adding the two contributions and integrating yields

$$
\boxed{\quad \mathcal I\le\delta^{-15/2}\mathcal I _ {\rm flat}.\quad}
$$

This estimate is deliberately coarse. It uses neither the angular momentum of the test ray nor pointwise bounds on derivatives of the stress. The affine factor matters even though every light path is a straight line in the chosen chart.

## An explicit nonconstant example

Take $f(x)=(e^{kx}-1)/(e^k-1)$, $k>0$. The conformal factor depends on time and radius. The compactness complement is

$$
F=\left(\frac{k(v-u)/2}{\sinh(k(v-u)/2)}\right)^2,
$$

in $[(k/2)^2/\sinh^2(k/2),1]$. Boundary expansion is positive because $f'>0$. This example tests the geometric assumptions alone. No assertion about a nonnegative Einstein–Vlasov distribution realizing it is needed.
