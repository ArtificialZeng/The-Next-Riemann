# Three null rectangles and the compactness of returning radiation

**Proposed proof of Question 03, 17 December 2026.** This is a working argument for expert scrutiny. The constant is intentionally weak. No independent verification, priority claim, or resolution of Question 04 is implied.

## Statement

In the smooth spherical class of [Question 03](../03-gravity.md), every noncentral symmetry sphere satisfies

$$
F=1-2m/r>10^{-12}.
$$

The proof uses the untrapped polar chart, nonnegative mass, affine completeness in both directions, a regular center, the radial propagation argument in [the rectangle estimate](diamond.md) and its local equations and stress inequalities. In particular it is not based on a stationary compactness theorem.

## Normalize at a putative near-marginal sphere

Measure all lengths in units of the radius of the selected sphere $O$. In the radial quotient write the metric $-w\thinspace du\thinspace dv$, with $r_u<0<r_v$ and $O=(0,0)$. Choose $w=1$ on the two null lines through $O$ and use a reciprocal rescaling to set

$$
-r_u(O)=r_v(O)=e/2,\qquad e=\sqrt{F(O)}.
$$

This is possible since $4(-r_u)r_v=wF$. Along the axes the coordinate parameters are affine. The arguments below use these coordinates only where the corresponding pairs of rays meet at positive radius.

Suppose $0<e\le 10^{-6}$. Set $d=1/4096$, $B=2d/e$. On the outward arms $u=0$, $0\le v\le B$ and $v=0$, $-B\le u\le0$ the radius stays between 1 and $1+d$. Indeed the outward slopes start at $e/2$, stay positive and are nonincreasing by null focusing in their respective outward parameters. The arms exist by null completeness and cannot return to the center.

On the inward arms define $U>0$ and $V>0$ by

$$
r(U,0)=1-d,\qquad r(0,-V)=1-d.
$$

They exist because the inward speed in the respective affine parameters is at least $e/2$ until this radius is reached. In particular $U,V\le B$.

## First and second rectangles

The future rectangle $[0,U]\times[0,B]$ and past rectangle $[-B,0]\times[-V,0]$ are complete. For the future rectangle the two endpoint events $(U,0)$ and $(0,B)$ are on the inward and outward arms from $O$. The future outward ray from the inner event and the future inward ray from the outer event cross before either can leave the interval between their starting radii. To see the ordering, continue the earlier ray to the later starting time. It stays on the appropriate side of the ray from $O$ of its own family by uniqueness. At large positive polar times the radial coordinate speeds in this compact annulus have a positive lower bound, as shown in [the lapse estimate](diamond.md#when-does-the-whole-rectangle-exist). The past argument is time reversed. The same reasoning applies to intermediate rays.

Throughout these rectangles $1-d\le r\le1+d$. The local estimate applies with $a=1-d$ and thickness $2d$. In particular the oscillation bound gives $w\ge 1/k$ in the present coordinates with $k=5/4$. This use of the estimate is independent of which two adjacent sides have $w=1$, since it bounds the integral of the absolute mixed derivative of $\log w$. Also $\int w\thinspace du\thinspace dv\le 130(1-d)d$ in each. Thus

$$
UB,VB\le130kd,\qquad U,V\le65ke<10^{-4}.
$$

The two inward arms have each lost $d$ of radius in an extremely short affine interval.

## Third rectangle and the axis issue

Put $x=u,\ y=-v$ toward the interior and define $f(x,y)=1-r(x,-y)$. Consider $[0,U]\times[0,V]$ in these variables. Both partial derivatives are positive, and

$$
f_x f_y=wF/4\le w/4 .
$$

The last inequality uses **nonnegative mass**, not a hypothetical lower bound on $F$. The boundary data on the coordinate axes are at most $d$.

First restrict attention to any complete subrectangle anchored at the origin on which $f\le3d$. The local rectangle estimate applies with $a=1-3d$ and thickness $3d$, giving $w\le k$ there. In particular

$$
f(x,y)\le d+\sqrt{kxy}.
$$

For a direct comparison, subtract $d+\sqrt{k'xy}$ with $k'>k$. A positive maximum on the closed subrectangle cannot lie on either axis. At an interior maximum or a maximum on the upper or right edge, both partial derivatives of $f$ are at least the respective derivatives of the barrier, using one-sided derivatives where needed. Their product would be at least $k'/4$. Take $k'\downarrow k$.

Here is why this estimate can be continued up to the entire third rectangle. Label each outward radial ray by the polar time at which it leaves the regular center, and each inward radial ray by its arrival time there. These times exist for the two families used here. In the smooth polar metric a ray followed toward the center has positive inward speed while $r>0$. If it did not reach the center, affine completeness and inward null focusing would force $r$ to reach zero in finite affine parameter anyway. At a regular center the polar quotient has a smooth timelike boundary. The two labels are smooth and strictly ordered within their respective families by the radial flow ODE.

For a point $(x,0)$ let $a(x)$ be its outward ray's departure time. For $(0,-y)$ let $b(y)$ be its inward ray's arrival time. These functions are respectively increasing and decreasing. A pair has a positive-radius intersection in the interior wedge exactly when $a(x)<b(y)$. In fact the two radial curves are strictly ordered in opposite ways at the two central times, and intersect uniquely in between. They extend outward to the required times since the outward polar speed has magnitude at most one. If the times coincide their intersection is at the center. Thus rectangles scaled from the origin by a common factor can fail to continue only by their inner corner reaching $r=0$, and the radius there tends continuously to zero in that event. The ray labels may be reparametrized by the affine coordinates on the axes, so this construction uses the same $w$ normalization as before.

At the first corner with $f=3d$, the comparison on the whole subrectangle would instead give $f\le d+\sqrt{kUV}<2d$. Such a corner must occur before a center encounter, and hence neither event occurs. This proves that the entire rectangle exists and satisfies the comparison.

## Contradiction

The mixed equation and $T _ {uv}\ge0$ imply

$$
f _ {xy}=r _ {uv}=-\frac{w\chi}{4r}+4\pi rT _ {uv}\ge-\frac{k}{4(1-3d)} .
$$

Integrating from the axes gives

$$
2d-\frac{kUV}{4(1-3d)}
\le f(U,V)\le d+\sqrt{kUV}.
$$

But $U,V<10^{-4}$ and $k=5/4$ make the left side strictly greater than the right side. Thus $e\le10^{-6}$ is impossible.

## Scope and attack points

The argument uses both time directions. A one-sided collapsing shell need not supply the rectangles. A charged throat need not have the Vlasov stress Gram bound. A spacelike initial data set by itself says nothing about the existence of the first two complete rectangles.

The highest-priority checks are the affine normalization on all four arms, existence of the third rectangle before the center, and the mixed derivative signs in the rectangle estimate. The derivation controls compactness in spherical symmetry. It does not put an upper bound on the total redshift over arbitrarily many radial scales or prove the two-ended ray-volume conjecture.
