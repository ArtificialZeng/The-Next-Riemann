# A two-dimensional test for a dynamical spherical counterexample

Work in a centered spherical diamond of [04](04-rays.md), with areal radius $R$ at the waist. Take one entry generator parameter $s$, tip at zero, and use $r(s)$. Let $e=|p\cdot k|$ and $L$ the magnitude of the conserved angular momentum. Angular momentum zero can be omitted from the integral. Define

$$
\tau=\int _ {s}^{s _ {\ast}}\frac{r(\sigma)}{R}\frac{d\sigma}{\sigma},
\qquad z=\frac{Rse}{r(s)L}.
$$

Both are independent of affine normalization, and $z$ is independent of frequency. The corresponding exit coordinates are $\tau',z'$. The cost for the ray is $L(z+z')$.

## Exact reduction

On a null cone use canonical coordinates $s$, two angles, and their conjugate momenta. The generator covector has magnitude $e$. The two angular covectors in the unit sphere metric have polar coordinates $(L,\varphi)$. The full canonical measure is $ds\thinspace de\thinspace d\Omega _ {\rm pos}\thinspace L\thinspace dL\thinspace d\varphi$. Equivalently, in an orthonormal frame the flux measure contains $e\thinspace d^3p/p^0$ and $de/dp _ {\rm radial}$ in absolute value is $e/p^0$ at fixed transverse momentum. At fixed $L$, $ds\thinspace de=L\thinspace d\tau\thinspace dz$ in absolute value.

The exit variables depend only on $\tau,z$ by rotational symmetry and homogeneity. Liouville transport bijects the two strips up to null sets and preserves $d\tau\thinspace dz$ at fixed $L$. Indeed it preserves $L$ and the full measure and acts equivariantly on the frame of the position and angular direction. Integrating $L^2dL$ to the cutoff $L=1/(z+z')$ gives exactly

$$
\mathcal I=8\pi^2\int\frac{d\tau\thinspace dz}{(z+z')^3}.
$$

Here $\tau\in(0,T)$ with $T=\int_0^{s _ {\ast}}r(s)\thinspace ds/(Rs)$, and $z>0$. The width is finite for each regular diamond. Define

$$
M(h)=\mathrm{area}\lbrace (\tau,z):z<h,\ z'<h\rbrace .
$$

By the layer-cake identity and $\max(z,z')\le z+z'\le2\max(z,z')$,

$$
3\pi^2\int_0^\infty M(h)h^{-4}dh\le\mathcal I\le24\pi^2\int_0^\infty M(h)h^{-4}dh.
$$

This identifies the missing estimate. In particular the left side is at least $\pi^2 M(h)/h^3$ at any scale. A divergent sum of $M(2^k)/2^{3k}$ also suffices, by monotonicity and dyadic integration. A uniform $O(h^3)$ overlap near zero on its own misses the logarithmic endpoint. Abstract area preservation cannot settle this. On two equal strips the map $(\tau,z)\mapsto(T-\tau,z)$ has maximal overlap, without any claim that it can be realized as a null scattering map.

## Flat check

In a unit flat diamond $\tau=1-r _ {\rm in}$ and $z=\tan(\alpha _ {\rm in}/2)/r _ {\rm in}$, with angle measured from the outgoing radial direction. Equivalently $z=(1-v _ {\rm in})/(r _ {\rm in}\sqrt{1-v _ {\rm in}^2})$. Here $v$ is the outward radial direction cosine. The exit has $z'=(1+v _ {\rm out})/(r _ {\rm out}\sqrt{1-v _ {\rm out}^2})$. The flat straight line gives $v _ {\rm out}\ge v _ {\rm in}$ and both radii are at most 1. Thus $zz'\ge1$. There is no overlap below 1. As $T=1$, the tail $M(h)\le h$ is integrable against $h^{-4}$.

## A first dynamical test

For an arbitrary centered diamond with strictly increasing $r(s)$ on the cones, write $g=sr'/r$. Concavity gives $0<g\le1$, but supplies no positive uniform lower bound. On a polar areal section at the boundary, the static-frame endpoint formula becomes

$$
z=\frac{R}{r}\frac{g}{\sqrt F}\tan(\alpha/2),\qquad
T=\frac1R\int_0^R\frac{dr}{g}.
$$

Here the observer is the unit normal to the polar slice, and the angle is measured from the boundary generator oriented to the future. This follows from $|k^{\hat0}|=r'/\sqrt F$ and $L=rE\sin\alpha$. A thin focusing layer can make $g$ small after the layer. The next test is whether opposing layers can place **the same** positive-area family into both small $z$ strips. Track the area of the overlap, not just a single exceptional ray. Verify null matching and the two-sided history before claiming any counterexample.

## A single radial shell makes the one-sided strip logarithmically wide

On either outward-oriented cone let the interior be flat and the exterior be Schwarzschild, separated by one transverse radial null shell of mass $m_0>0$ at $r_0>2m_0$. Write $f=1-2m_0/r_0$. The radial affine speed is constant in each vacuum region. With the inner speed one, the outer speed is $f$. For example in ingoing Vaidya coordinates $-Fdv^2+2dv\thinspace dr+r^2d\omega^2$, the transverse null ray has $dr/dv=F/2$ and $dv/ds$ continuous at the jump, since its geodesic equation contains $\partial_r F$ but no $\partial_v F$. This model gives

$$
s=r_0+(r-r_0)/f,\qquad
g=1-2m_0/r=F,\qquad
T=1+\frac{2m_0}{R}\log\frac{R-2m_0}{r_0-2m_0}
$$

in the exterior, with $g=1$ inside. Thus a fixed exterior width in areal radius seems to permit a logarithmically large $T$ as $f\downarrow0$. In this **one-sided** comparison geometry no regular future has been imposed.

To retain an untrapped rectangle in the exterior, the two-sided length estimate in [diamond.md](diamond.md) does **not** by itself exclude this logarithm. The corresponding integral of $F^{-1/2}$ stays finite. However, the strip area alone is misleading. The one-sided portion of the cost cutoff on any region where $1-\cos\alpha\ge\eta>0$ has integral bounded by a constant times $\int r^2\thinspace dr/(R^3 F^2)$ in the exterior, so approaching $F=0$ still calls for control of the other endpoint. A purely radial shell continued to its collapse fails the scattering requirement. The decisive missing test is a turning shell or exchange of energy before that collapse. Neither the logarithm nor the bounded proper length answers this.
