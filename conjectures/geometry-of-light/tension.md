# Trace-free matter, dominant energy and untrapped spheres still do not suffice

**Proposed local counterexample.** Consider the conjecture obtained from [04](04-rays.md) by replacing the full scattering history and Vlasov equation by a smooth neighborhood of the diamond, vanishing scalar curvature, the dominant energy condition and $0<F\le1$ on every symmetry sphere. This weaker set of assumptions allows $\mathcal I$ to diverge along a sequence. The construction has radial tension. It is **not** a counterexample to the actual Einstein–Vlasov question. It substantially strengthens [the first local counterexample](conformal.md), where the trace and absence of trapping both failed.

## The geometry

Use $u=t-\rho$, $v=t+\rho$, $0\le u\le v\le1$ as in [the one-variable reduction](scalar-flat.md). For $k\ge8$ put

$$
f(x)=\frac12\left(1+\frac{\tanh(k(x-1/2))}{\tanh(k/2)}\right),\qquad
g _ {\rm spacetime}=\Omega^2\eta,\qquad
\Omega=\frac{f(v)-f(u)}{v-u}.
$$

Here $\eta$ is the flat metric. At the center use the positive smooth even continuation of the divided difference. The two tips are regular, the angular area scale is $r=(f(v)-f(u))/2$, the waist radius is $1/2$ and both cones expand strictly to the waist. Their generators have no cuts or conjugate points there, since all the unparametrized paths and cuts are Minkowskian and $\Omega$ is smooth and positive. Put $d=v-u$ and $h=kd$. Direct calculation gives

$$
R=0,\qquad F=\frac{f'(u)f'(v)}{\Omega^2}=\left(\frac h{\sinh h}\right)^2 .
$$

Thus the interior and boundary are untrapped in the spherical sense for every finite $k$, but the infimum across the family is zero. Matter is defined locally by $8\pi T _ {ab}=G _ {ab}$. No global completion is being imposed.

## Checking the energy condition

For $h>0$ set $D=k\coth h-1/d>0$. Direct differentiation in the double-null metric gives

$$
8\pi T _ {uu}=\frac{2f'(u)}{r}D,\qquad
8\pi T _ {vv}=\frac{2f'(v)}{r}D,\qquad
8\pi T _ {uv}=\frac{\Omega^2(1-F)}{2r^2}.
$$

For example, $-2(r _ {uu}-r_u\partial_u\log\Omega^2)/r$ gives the first component, and $r _ {uv}=0$ gives the last. Spherical symmetry removes mixed angular terms. A radial boost equalizes the first two components, since both are positive. In this orthonormal rest frame the energy density and principal pressures are

$$
\rho_E=\frac2{\Omega^2}(\sqrt{T _ {uu}T _ {vv}}+T _ {uv}),\quad
p_r=\frac2{\Omega^2}(\sqrt{T _ {uu}T _ {vv}}-T _ {uv}),\quad
p_T=\frac2{\Omega^2}T _ {uv}.
$$

Hence $\rho_E\ge |p_r|,|p_T|$ and $\rho_E=p_r+2p_T$. Continuity handles the axis. But

$$
\frac{\sqrt{T _ {uu}T _ {vv}}}{T _ {uv}}
=\frac{2(h\coth h-1)\sqrt F}{1-F}\longrightarrow0
\qquad(h\to\infty).
$$

Therefore $p_r<0$ on an open region for large $k$. In a Vlasov gas $T(X,X)$ is an integral of squares against a nonnegative measure for every vector $X$, even spacelike ones. The negative radial pressure is a decisive exclusion. The [three-rectangle argument](gap.md) uses exactly the opposite inequality $T _ {uv}^2\le T _ {uu}T _ {vv}$.

## The low-cost set has enough volume

Use unit **flat covector** energy on the slice $t=1/2$. Null trajectories in these coordinates are straight lines, and the measure is $d^3x\thinspace d\Omega_n$ with no $\Omega$ factors, as in [scalar-flat.md](scalar-flat.md). From either tip let $q$ be the flat distance from the tip divided by $1/2$. By the reflection $f(1-q)=1-f(q)$, both cone factors are $\Omega(q)=f(q)/q$. The ratio of curved to flat corrected endpoint cost is

$$
A_k(q)=\frac{q^2}{f(q)^3}\int_0^q(f(s)/s)^2\thinspace ds.
$$

This factor follows from $s _ {\rm affine}/(l\Omega(l)^3)$ with $l=q/2$. In particular the power in front of the integral is **two**.

For $1/2\le q\le1/2+1/k$ the integral is at most $40/k$. To see this, on $[0,1/4]$ one has $f(s)/s\le4k e^{-k/2}$ by the derivative formula. Its squared integral there is at most $4k^2e^{-k}\le1/k$ for $k\ge8$. On $[1/4,1/2]$, $f(s)\le2e^{-2k(1/2-s)}$, so the squared integral is at most $16/k$. The remaining interval has length at most $1/k$ and integrand at most 4. Thus $A_k(q)\le320/k$ since $f(q)\ge1/2$.

For a central point $x$ and direction $n$ scale the spatial coordinate to $X=2x$. Write $z=X\cdot n$ and $B=|X|^2-z^2$. The two endpoint parameters are

$$
q _ \pm=\frac{1\pm z}{2}+\frac{B}{2(1\pm z)}.
$$

Restrict to $|z|\le1/(8k)$ and $1/(2k)\le B\le1/k$. Then both $q _ \pm$ lie in $[1/2,1/2+1/k]$, and $|X|<1$. This set of rays has flat measure

$$
\frac{4\pi^2}{8}\cdot\frac{1}{4k}\cdot\frac{1}{2k}=\frac{\pi^2}{16 k^2}.
$$

In a flat diamond of half-duration $1/2$ each corrected endpoint weight is at most one. On this set the sum of the two curved costs is at most $640/k$. It follows that

$$
\boxed{\displaystyle
\mathcal I(D_k)\ \ge\ \frac{\pi^2}{16\cdot640^3}\thinspace k.}
$$

This elementary lower bound is deliberately small. Its purpose is to prove unboundedness, without a numerical extrapolation.

## An earlier false lead and a useful control

Taking $f(x)=(e^{2kx}-1)/(e^{2k}-1)$ gives **the same** function $F(u,v)$ as above. Its two boundary factors are very different. On any fixed compact subinterval of $0<q<1$, the lower-cone factor $A_k(q)$ grows exponentially because $\int_0^q(f(s)/s)^2ds$ is bounded below by a constant times $f(q)^2/k$ using the last interval of length $1/k$. Thus the same central set does not prove divergence for that profile. An early estimate based only on one end was discarded.

The [three-sphere estimate](sharp.md) now resolves this control case. The signs of the null stresses follow from the same monotonicity of $F$ in the respective null variables. Write $t=f^{-1}(1/2)=\log((1+e^{2k})/2)/(2k)$. The *areal* half cuts have coordinate widths $t$ and $1-t$, so

$$
\sqrt{F _ -F _ +/F _ {\ast}}=k t(1-t)\big[\coth(kt)+\coth(k(1-t))\big]\longrightarrow 2\log2 .
$$

Indeed $k(1-t)\to(\log 2)/2$ and $\coth((\log2)/2)=3$. The integral stays bounded. In the symmetric case $t=1/2$ and the same formula grows as $k/2$. The two metrics agree on $F$ **as a function of coordinates**, but the cuts at a specified areal radius see different values. The limit displayed here concerns the three-sphere ratio only.

Run [stress_check.py](stress_check.py) using Python 3, NumPy, SciPy and SymPy. The [record](stress_checks.txt) separates symbolic identities and rational estimates from numerical integration on the specified rectangle. The rectangle is only a subset of the crossing rays.

This family tests the source assumptions, not the possibility of constructing such matter in a laboratory. The metric is defined locally, and the calculation supplies no asymptotically flat complete scattering development. The two-sided phase volume for genuine massless Vlasov matter remains open.
