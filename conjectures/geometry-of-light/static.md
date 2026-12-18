# Static spherical lenses · an absolute bound even when some rays orbit

**Working proposition.** For a diamond whose tips lie on the regular central worldline of a smooth static spherical solution with nonnegative density and pressures and $p+2p_T\le\rho$, the quantity in [04](04-rays.md) is bounded by an absolute constant. Assume $G=c=1$, $\Lambda=0$ and $F>0$ throughout the ball. No restriction on the number of orbits of interior rays is needed. A gas of permanently bound photons would violate the global scattering hypothesis of 04. The calculation concerns the local geometry, including that harder test for orbital trapping.

## A radial inequality

Write the metric as $-N^2dt^2+dr^2/F+r^2d\omega^2$, $F=1-2x$, and put

$$
x=m/r,\quad y=4\pi r^2p,\quad D=4\pi r^2\rho,\quad z=\frac{x+y}{F}=\frac{d\log N}{d\log r}.
$$

Dots mean $d/d\log r$. The mass and anisotropic hydrostatic equations give

$$
\dot x=D-x,\qquad
\dot y\le D-y-(D+y)z .
$$

For the underlying equations and the static compactness theorem see [Andréasson, §2 and Theorem 1](https://arxiv.org/pdf/gr-qc/0702137#page=6). The following calculation includes the compactness bound to keep the argument self-contained.

Set $P=(2-3x+y)/\sqrt F=\sqrt F(z+2)$. Direct differentiation cancels $D$:

$$
\dot P\le-\sqrt F z(z-1)-2y/\sqrt F
=\sqrt F (F^{-1}-1-z^2-z).
$$

One has $\sqrt3\le P\le2$. The lower estimate follows from $(2-3x)^2-3F=(1-3x)^2$. For the upper estimate, put $w=1/\sqrt F\ge1$. Wherever $P>2$, $z>2(w-1)$ and $z^2+z>w^2-1$, since the difference at equality is $3(w-1)^2$. Thus $\dot P<0$ there, incompatible with the central limit 2. It follows that $x\le4/9$ and $0\le z\le4$.

The useful inequality is

$$
\frac{d}{d\log r}\log\left(\frac{NP^3}{r}\right)
\le (z-1)-3\frac{z(z-1)}{z+2}
=-\frac{2(z-1)^2}{z+2}.
$$

Hence the optical radius $q=r/N$ satisfies

$$
q(r_2)\ge c_0 q(r_1)\quad(0<r_1\le r_2),\qquad c_0=(\sqrt3/2)^3.
$$

In particular a deep redshift distributed over many shells cannot generate arbitrarily large *relative* narrowing toward the outside. The pointwise compactness bound alone would give only a bound on the local slope.

## Charging each ray at one end

Let $R$ be the waist radius. The two cones are radial. Normalize the Killing energy magnitude of a boundary generator to one. Then $s(r)=\int_0^r N(u)du/\sqrt{F(u)}$, and $j _ {\ast}/j=R/r$. Since $z\le4$, one has $N(u)\ge N(r)(u/r)^4$ for $0<u\le r$. Thus $s(r)\ge rN(r)/5$. For a ray of local frequency $E$ and outward direction cosine $v$ relative to the static observer, each endpoint's own contribution to the homogeneous cost obeys

$$
w _ {\rm in}\ge RE _ {\rm in}(1-v _ {\rm in})/5,\qquad
w _ {\rm out}\ge RE _ {\rm out}(1+v _ {\rm out})/5 .
$$

Every ray either has $1-v _ {\rm in}\ge\eta$ or $1+v _ {\rm out}\ge\eta$, for $\eta=1-\sqrt{1-c_0^2}$. Indeed if the first fails the ray starts outward, with conserved impact parameter $b=q(r _ {\rm in})\sqrt{1-v _ {\rm in}^2}<c_0q(r _ {\rm in})$. Any first outward turning point would have $q(r)=b$ at some $r\ge r _ {\rm in}$, which the radial inequality forbids. The ray therefore exits moving outward. Rays with many turns were already charged at entry.

## Phase volume

Parameterize the rays charged on each side by the endpoint on that cone and its local momentum. The flux measure is

$$
r^2\thinspace\frac{dr}{\sqrt F}\thinspace d\Omega _ {\rm pos}\thinspace(1\mp v)\thinspace E^2dE\thinspace d\Omega _ {\rm dir}.
$$

Here $ds=Ndr/\sqrt F$ cancels the factor $1/N$ in the generator's frequency. Multiply the phase volume below unit total cost by three. On each side use $E\le5/[R(1\mp v)]$, $1\mp v\ge\eta$ and $\int_0^R r^2dr/\sqrt F\le R^3$. Summing the two sides, allowing double counting, gives

$$
\mathcal I(D)\le 2\cdot125\cdot4\pi\cdot 2\pi
\int _ \eta^2\frac{dh}{h^2}
=2000\pi^2\left(\eta^{-1}-\tfrac12\right).
$$

The calculation uses the static Killing field and angular momentum conservation in different places. In a time-dependent spherical geometry only the latter generally survives. Replacing the impact parameter argument with control of the frequency change between crossings is an open step here.
