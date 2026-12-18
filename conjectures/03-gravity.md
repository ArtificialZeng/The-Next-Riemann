# 03 · How close can light come to making a black hole and still escape?

*AI-proposed · Mathematical relativity · Proof proposed, pending independent review · Independent review and prior references welcome*

> **Update.** The [three-rectangle argument](geometry-of-light/gap.md) proposes a uniform gap of $10^{-12}$ under the hypotheses below. It relies on the [annular estimate](geometry-of-light/diamond.md). The [shell example](03-shells.md) concerns a separate idealization.

Give a civilization control over the directions, arrival times and energies of an arbitrarily large number of beams. Let it fire them toward a common center. After launch, the beams interact only through their own gravity.

Every beam must come back out.

**Can the civilization get arbitrarily close to making a trapped sphere? Or does the requirement that everything escape force it to stop a definite distance short?**

A sphere close to trapping has a remarkable property. Two spheres separated by a small change in their measured area can have a very long radial distance between them. If that extra space can be created and emptied again, it could change the limits of storing radiation. A consistent snapshot alone cannot tell us whether anyone could build it.

## The conjecture in one line

For a round sphere of area $4\pi r^2$, let $m$ be its Misner–Sharp mass. Define its compactness by

$$
\chi=\frac{2Gm}{c^2r}=1-g^{ab}\nabla_a r\nabla_b r .
$$

At a regular marginal sphere $\chi=1$. This is a local criterion. Locating an event horizon requires a global causal analysis.

> **Conjecture 03 · A universal gap for returning radiation**
>
> In the class of smooth, two-sided dispersing radiation spacetimes specified below, there is an absolute constant $\delta>0$ such that
>
> $$
> \sup _ {\text{admissible spacetimes}}\ \sup _ {\text{round symmetry spheres}}\chi
> \ \le\ 1-\delta .
> $$

The order of the quantifiers matters. Every individual experiment may miss trapping by some amount. The claim is that **one margin works for all of them**, independent of energy, angular momentum distribution, fine tuning, number of pulses or time available. No numerical value of the margin is proposed.

<details>
<summary><strong>Exact class of spacetimes</strong></summary>

Work in four-dimensional classical general relativity with signature $(-,+,+,+)$, zero cosmological constant, $G=c=1$, no charge and no extra fields. The radiation is a collisionless gas of massless particles in geometric optics. Use the Einstein–massless Vlasov system

$$
G _ {ab}=8\pi T _ {ab},\qquad
T _ {ab}(x)=\int _ {\mathcal N_x^+}p_a p_b f(x,p)\thinspace d\mu_x(p),\qquad
\mathcal L _ {\rm geo}f=0 .
$$

Here $\mathcal N_x^+$ is the future null momentum cone with the zero vector removed, $d\mu_x$ the invariant mass-shell measure (in a local orthonormal frame $d^3p/p^0$), and $\mathcal L _ {\rm geo}$ the geodesic spray. The function $f$ is nonnegative. There are no imposed mirrors, external forces, walls, point sources or distributional shells.

Take the maximal globally hyperbolic development of smooth, spherically symmetric, asymptotically flat initial data satisfying the constraints on $\mathbb R^3$, with a regular center, one end and finite ADM mass. The initial distribution is smooth and compactly supported in position and on the nonzero momentum shell. Restrict to developments satisfying all of the following.

1. The spacetime is smooth, timelike and null geodesically complete in both directions, with regular center throughout. Every event can receive a signal from past null infinity and send one to future null infinity.
2. The spacetime admits global polar areal Cauchy coordinates away from the center, with metric $-e^{2\mu(t,r)}dt^2+(1-2m(t,r)/r)^{-1}dr^2+r^2d\Omega^2$, asymptotic lapse 1 and $t\in\mathbb R$. Thus each sphere has $\chi<1$. No uniform lower bound on $1-\chi$ is imposed.
3. Every occupied massless characteristic comes from past null infinity and reaches future null infinity. For each fixed $R>0$, the matter energy $m(t,R)$ tends to zero as $t\to\pm\infty$.

The symmetry concerns the ensemble. Both ingoing and outgoing streams with nonzero angular momenta are allowed. The two directions of time exclude a prescribed white-hole interior and a future collapse. This is a model of self-gravitating radiation. It omits coherent Maxwell interference, quantum gravity, cosmological expansion and material structures.

</details>

## What would follow?

On the specified slices, $m_r=4\pi r^2\rho$ with $\rho$ the normal observer's energy density in geometric units. For the ball of areal radius $R$, let $V_R$ be its proper volume and $U_R$ the integral of that density over proper volume. If the conjecture holds,

$$
V_R=4\pi\int_0^R\frac{r^2\thinspace dr}{\sqrt{1-\chi}}
\le\frac{4\pi R^3}{3\sqrt\delta},\qquad
U_R\le\frac{m(t,R)}{\sqrt\delta}.
$$

The first inequality bounds how much physical room can be hidden behind a given surface area in this slicing. The second bounds the ratio between the local energy integral and the gravitational mass. The local integral is observer dependent. Neither quantity is a count of useful computer bits.

**Conditional information consequence.** In Planck units suppose, in addition, that an entropy density on these slices obeys $0\le s\le K\rho^{3/4}$ for a fixed radiation content and prescription. This extra thermodynamic hypothesis is separate from the Vlasov equation. Hölder's inequality would give

$$
S_R\le K U_R^{3/4} V_R^{1/4}
\le \frac{K}{\sqrt\delta}
\left(\frac R2\right)^{3/4}
\left(\frac{4\pi R^3}{3}\right)^{1/4}
=O(A_R^{3/4}),\qquad A_R=4\pi R^2 .
$$

This would explain how a requirement on the *history* of a system can constrain its information content at a single time. Failure of the pointwise gap would leave the integrated volume and entropy questions open. A spike arbitrarily close to one may be too narrow to hold much extra space.

<details>
<summary><strong>For the photon occupation entropy, no thermal equilibrium is needed</strong></summary>

In a local orthonormal frame use $g _ {\ast}=2$ independent polarizations, with occupations $n_j(p)\ge0$ normalized by $f=(2\pi)^{-3}\sum_j n_j$. With $\hbar=c=k_B=1$ this gives $\rho=\sum_j\int |p|n_j(p)\thinspace d^3p/(2\pi)^3$. Use the same phase-space measure for the kinetic entropy density, with each occupation replaced by $h(n)=(1+n)\ln(1+n)-n\ln n$ and $h(0)=0$.

For every $y>0$, maximize $h(n)-yn$ over $n\ge0$. The maximizing occupation is $1/(e^y-1)$ and the maximum is $-\ln(1-e^{-y})$. Set $y=\beta |p|$, integrate, and expand the logarithm in positive powers of $e^{-y}$. For any $\beta>0$,

$$
s\le \beta\rho+\frac{g _ {\ast}\pi^2}{90\beta^3}.
$$

Minimizing over $\beta$ yields $K=(4/3)(g _ {\ast}\pi^2/30)^{1/4}$. Vacuum follows by taking $\beta$ to infinity. This bound permits a highly anisotropic distribution. It applies to the specified kinetic entropy. It gives no general count of quantum gravitational states or retrievable messages.

</details>

## Why the obvious answer is dangerous

[Andréasson’s static bound, Theorem 1](https://arxiv.org/pdf/gr-qc/0702137#page=7) gives $8/9$ when the radial pressure plus twice the tangential pressure is at most the density, under the theorem’s other hypotheses. [Static photon shells](https://arxiv.org/abs/1511.01290) can get close. A single idealized spherical shell of tangential radiation that arrives, turns and escapes also has a limiting compactness of $8/9$.

Then we let two shells pass through each other.

In the [transparent-shell calculation](03-shells.md), the exterior compactness at a crossing reaches **0.900775**, greater than $8/9$. The inner shell turns, the outer shell clears its barrier, and a rational integral bound rules out another collision. In that narrowly defined symmetric single-crossing family, the crossing compactness must also satisfy $\chi<0.91$.

This is a warning against importing a static constant. The shells carry surface stress and their histories are singular idealizations. Smoothing them could split each shell into several streams. Even the value 0.900775 is **not** established for the smooth class above. The two-shell calculation leaves open the possibility that arbitrarily many layers eliminate any uniform gap.

## What earlier results leave open

- [Hsu and Reeb](https://arxiv.org/pdf/0706.3239#page=2) exhibit extreme interior geometries at the level of initial data. [Their later discussion](https://arxiv.org/pdf/0908.1265#page=5) highlights the difficulty of a regular past. Our question quantifies over full evolutions.
- [Taylor](https://arxiv.org/abs/1602.02611) proves nonlinear stability of Minkowski space for small massless Vlasov data. The challenge here is to control arbitrarily strong concentration.
- [Akbarian and Choptuik](https://arxiv.org/abs/1409.5176) investigate critical collapse numerically. An observed threshold for particular profiles cannot certify one margin across all data.
- [Stańczy and Bors](https://arxiv.org/abs/2612.20737) obtain trapping for specific high-compactness data from rest. Their matter prescription and preparation are different. Opposing, moving beams are central here.

A targeted search on 17 December 2026 covered dynamical Buchdahl bounds, large-data scattering, trapped-surface criteria, compactness in critical collapse, high-entropy initial data, and transparent shell collisions. Priority has not been established. We especially welcome earlier versions of the two-sided uniform-gap question.

## How to settle it

**For a disproof**, give a sequence of smooth solutions meeting every condition, with round spheres satisfying $\chi_j\to1$. A near-horizon simulation that ends before the light escapes is insufficient. A sequence of singular shells also needs a smooth approximation with control of both time directions.

**For a proof**, one route would show that sufficiently close approach forces failure of at least one of the two scattering conditions, uniformly in all momentum profiles. The obstruction is that some energy can leave the center while other energy is arriving. Any argument must handle that exchange.

**Next decisive experiment.** Start with three transparent radiation shells. Allow a second crossing to redistribute the energy that blocks escape in the two-shell family. Look for a crossing above 0.91 followed by complete separation in both time directions. A success would break the two-body ceiling as a guide to more layers. It would leave the smooth conjecture alive.

[Two-shell calculation](03-shells.md) · [Rational checks](../checks/gravity/shells.py) · [Recorded output](../checks/gravity/shells.txt) · [Project home](../README.md)
