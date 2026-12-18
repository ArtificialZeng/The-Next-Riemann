# A lower bound from localized pulses

**Status** · Analytic argument for a lower bound in the [proposed model](02-light.md), pending independent review. This is the feasible side of the problem. The ceiling and its coefficient remain conjectural.

Take a ball of radius $R$ available for a time $T>0$. Let $J$ be any positive integer with $(J-1)2R<cT$. Define

$$
p=\Pr[Z\ge1]\quad (Z\sim\mathcal N(0,1)),\qquad
b=\ln 2+p\ln p+(1-p)\ln(1-p).
$$

Then the proposed control model admits the bound

$$
N(W,E)\ \ge\ b J\left\lfloor
\left(\frac{2ER}{5J\hbar c}\right)^{1/4}
\right\rfloor^3 .
$$

For fixed shape under common dilation by $L$, this gives growth at least proportional to $L^{3/4}$ at fixed energy. For long availability choose $J=\lceil cT/(2R)\rceil$. Up to the floor, the expression scales as $(E/\hbar c)^{3/4}(R^3+R^2cT)^{1/4}$. It does not fix the leading constant, nor give the proposed overlap formula for multiple sites.

## 1. One sign in one small ball

Use units $\hbar=c=\epsilon_0=1$. Normalize the Maxwell fields so that the vacuum-subtracted energy of a classical displacement is half the squared spatial $L^2$ norm of its electric and magnetic fields combined. The Fourier transform is unitary. For a real smooth compactly supported transverse field $f$ of unit norm, the electric quadrature $E(f)$ in vacuum is centered Gaussian with

$$
v=\tfrac12\int |k|\thinspace|\widehat f(k)|^2\thinspace d^3k\le\tfrac12\Vert \nabla f\Vert _ 2 .
$$

Indeed each transverse oscillator has vacuum momentum variance $|k|/2$, and the inequality is Cauchy–Schwarz. Here $E(f)$ denotes an observable, distinct from the scalar energy budget $E$.

Choose $f$ proportional to $\nabla\times(u e_z)$ in a ball of radius $r$. We may take $\Vert \nabla f\Vert _ 2<5/r$. To see this on the unit ball first use $u=(1-|x|^2) _ +^3$. By rotational symmetry the ratio of squared norms for the curl is

$$
\frac{\Vert \nabla f\Vert _ 2^2}{\Vert f\Vert _ 2^2}
=\frac{\Vert \Delta u\Vert _ 2^2}{\Vert \nabla u\Vert _ 2^2}
=\frac{512/77}{1536/5005}=\frac{65}{3}<25.
$$

The displayed radial integrals omit the same factor $4\pi$. The zero extension belongs to $H^2$. Shrink its support slightly and convolve with a smaller smooth mollifier. Convergence in $H^2$ preserves the strict inequality for a sufficiently close approximation. Scaling to radius $r$ gives the stated estimate.

Encode a fair sign $s=\pm1$ by shifting the electric field by $sa f$ with $a=\sqrt{5/(2r)}$ and zero magnetic shift. The magnetic Weyl generator smeared with the compact vector potential of $f$ implements this translation by the equal-time Maxwell commutator, with generator sign chosen accordingly. See [Białynicki-Birula and Białynicka-Birula, Eqs. (52)–(54)](https://arxiv.org/pdf/0903.3712#page=7) for localized coherent fields. Ramp the displacement from zero. Energy is at most $a^2/2=5/(4r)$ and reading the sign of $E(f)$ errs with probability at most $p$, since $v\le a^2$.

## 2. Many pulses without independent vacuum noise

In a concentric cube of side $R$, place $m^3$ cells of side $R/m$. Each holds a pulse of radius $r=R/(2m)$ with support strictly inside its ball. The cube fits inside the control region. Use a joint product of sign-controlled Weyl displacements at a single time. The full cube lies in a slightly larger open ball with closure inside the source.

Repeat at $J$ times separated by strictly more than $2R/c$. In three spatial dimensions the free Maxwell field strengths solve the wave equation, and compact Cauchy data leave the source ball completely after this time by the Kirchhoff sphere formula. Their commutators are derivatives of the massless wave commutator, also supported on the light cone. Thus a later pulse has no energy cross term with earlier pulses at injection. Within an epoch the disjoint supports give the same conclusion. Free propagation conserves the energy. Even during each ramp the mean field energy stays within

$$
\frac{5Jm^4\hbar c}{2R}.
$$

Use the largest integer $m$ allowed by this expression, with the zero case trivial.

Read all the signs on the **final** state using the freely transported quadratures, equivalently their interaction-picture representatives at the injection times. These observables commute across the disjoint cells and the strictly timelike separated epochs. All other displacements commute with each tested quadrature. This is a joint measurement on the outgoing field in principle. No measurement feeds back into the protocol.

Let $X$ be the $Jm^3$ independent signs and $Y$ the joint readout. Its errors may be correlated. With $h$ the binary entropy in nats,

$$
H(X\mid Y)\le\sum_i H(X_i\mid Y_i)\le Jm^3 h(p).
$$

Hence $I(X;Y)\ge Jm^3 b$. The field is an equal mixture of a finite list of pure coherent states, so [Holevo’s theorem, Theorem 5.49](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.pdf#page=154) bounds the accessible information by its von Neumann entropy. The states span a finite-dimensional subspace, on which the measurement can be compressed. This proves the displayed lower estimate under the stated idealizations.

## What is still missing

The argument spends a fixed energy per pulse of order $\hbar c/r$ and deliberately leaves many modes unused. Sharpness requires a much denser construction. A general upper bound must control protocols beyond classical sign encodings. Extending the argument to curved spacetime would also require addressing late-time wave tails. None of these steps follows from the profile integration in [the check](../checks/light/packet.py).
