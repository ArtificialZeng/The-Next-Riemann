# 04 · Can gravity create an unlimited number of cheap paths for light?

[Guide to the derivations](guide.md) · [中文综述](README.md)

*Candidate, 17 December 2026. The proposed inequality is unproved. No claim of priority or historical standing.*

A civilization builds an experiment out of light. Two events fix the earliest possible instruction and the latest possible report. A beam can be almost invisible to gravitational focusing if it travels alongside the light that defines the experiment's boundary. Can it do this **both on the way in and on the way out**, for arbitrarily many independent paths?

Here is a proposed obstruction. It counts paths even if nobody uses them. If it holds, a bound on the entropy of the light follows from geometry and kinetics. The conjecture is stronger than that consequence.

## A dimensionless question

Use Planck units. Work in a smooth globally hyperbolic four-dimensional spacetime solving the Einstein equations with $\Lambda=0$ and a nonnegative massless Vlasov gas as the only matter. Vacuum is allowed. Require smooth asymptotically flat initial data on $\mathbb R^3$, finite ADM mass and compact support of the initial gas on the nonzero mass shell. Require both timelike and null geodesic completeness in both directions, regular asymptotic ends with complete past and future null infinities, every event in $I^+(\mathscr I^-)\cap I^-(\mathscr I^+)$, and every occupied characteristic to run from $\mathscr I^-$ to $\mathscr I^+$. No symmetry or smallness assumption.

Choose any two events $P\ll Q$. In the compact diamond $D=J^+(P)\cap J^-(Q)$ require two smooth null cones, apart from their vertices, meeting transversely at a smooth spacelike sphere $B$ of area $A$. Require no cuts or conjugate points up to and including $B$ and nonnegative expansion on each cone **from its own tip toward $B$**. Take a smooth spacelike Cauchy section $\Sigma$ of the open diamond with closure a ball bounded by $B$. Cones with creases and experiments with horizons are outside this formulation.

On either cone use affine parameter $s$ from its tip, tangent $k$, and $dA_s=j(s,\theta)^2d\Omega _ {\rm tip}$. Write $s _ {\ast}(\theta)$ for the parameter at $B$ and $j _ {\ast}=j(s _ {\ast},\theta)$. Thus $j _ {\ast}/j$ is the square root of the area magnification of the same pencil continued to the waist. It is independent of the choice of tip observer. A change of affine normalization rescales $s$ and $k$ inversely.

For $x\in\Sigma$ and a unit tangent direction $n$, launch a future null geodesic with momentum $p=N+n$, where $N$ is the future unit normal of the section. Parallel transport $p$ along the trajectory. Evaluate one term at the entry and the other at the exit, using the corresponding boundary generators:

$$
W(x,n)=\left.\frac{j _ {\ast}}{j}s|p\cdot k|\right| _ {\rm in}
       +\left.\frac{j _ {\ast}}{j}s|p\cdot k|\right| _ {\rm out}.
$$

The measure-zero rays through a tip can be omitted. Define

$$
\boxed{\displaystyle\mathcal I(D)=\int _ \Sigma\int _ {S^2_x}
  \frac{d\Omega_n\thinspace dV _ \Sigma}{W(x,n)^3}.}
$$

> **Conjecture 04.** There exists an absolute finite constant $C$ with $\mathcal I(D)\le C$ for every admissible spacetime and diamond.

The [compactness argument](boundary-map.md) gives finiteness for each fixed regular diamond. A disproof therefore needs a family with unbounded $\mathcal I$. A counterexample in vacuum alone would suffice. No optimal constant is proposed.

**Equivalent formulation using the two boundaries.** Normalize each crossing ray so the larger of its two individual costs equals one. Count the directions on the boundary where that larger cost occurs, assigning ties to entry. With the canonical measures specified in [the boundary-map derivation](boundary-map.md), the resulting sum $\mathcal O$ satisfies $\mathcal O/8\le\mathcal I\le\mathcal O$. Thus a uniform bound on $\mathcal O$ is equivalent to 04 without symmetry. This fixes the single-experiment issue and gives a way to test strong lensing while keeping images with different directions distinct.

### What does this measure?

Extend the cost homogeneously to arbitrary positive local frequency $E$ by $w=E W$. The geodesic Liouville measure on a section is $dV _ \Sigma\thinspace d\Omega_n\thinspace E^2dE$. The region $w\le1$ has measure $\mathcal I/3$. Since rays have the same endpoints and transported momentum on every section, Hamiltonian transport preserves this region and its volume. This proves independence from slicing and explains the exponent three. Equivalently, the measure follows by contracting the invariant mass-shell measure $d^3p/p^0$ with the section flux $|N\cdot p|$. For related changes of observer see [Chernov and Nemirovski](https://arxiv.org/abs/1709.01741).

A single boundary alone cannot give the proposed bound. At a regular point of that cone, use a local unit-frequency sphere and write $\alpha$ for the angle from its generator, reversing the generator if needed. The flux factor vanishes like $1-\cos\alpha$ and the one-sided cost does too. The integral therefore contains $\int_0^\epsilon\sin\alpha\thinspace(1-\cos\alpha)^{-2}d\alpha=\infty$. The two ends have to work together.

## Why the inequality would matter

For this argument take $g _ {\ast}$ fixed polarizations and occupations $f_i\ge0$ transported without collision. Normalize $T _ {ab}=\sum_i\int p_a p_b f_i\thinspace d^3p/((2\pi)^3p^0)$. The total cost of the occupied rays is

$$
H=\sum_i\int _ \Sigma w f_i\thinspace dV _ \Sigma\thinspace d^3p/(2\pi)^3 .
$$

By flux conservation, the entry contribution on the past cone equals $\int (j _ {\ast}/j)sT _ {kk}j^2\thinspace ds\thinspace d\Omega _ {\rm tip}$, and likewise for the exit. Null Raychaudhuri gives $-j''=(4\pi T _ {kk}+|\sigma|^2/2)j$. Since $j(0)=0$ and $j'(s _ {\ast})\ge0$, each cone costs at most

$$
\frac{1}{4\pi}\int j _ {\ast}\left(j _ {\ast}-s _ {\ast}j'(s _ {\ast})\right)d\Omega _ {\rm tip}
\le \frac{A}{4\pi}.
$$

Thus $H\le A/(2\pi)$ **without** the conjecture. There is a useful refinement replacing $A/(2\pi)$ by the sum of the two displayed deficits. Shear consumes some of the available focusing.

Use the kinetic entropy $S=\sum_i\int _ \Sigma h(f_i)dV _ \Sigma\thinspace d^3p/(2\pi)^3$, $h(z)=(1+z)\log(1+z)-z\log z$, $h(0)=0$. The single-mode inequality $h(z)-yz\le-\log(1-e^{-y})$ for $y>0$, with $y=\beta EW$, gives

$$
S\le\beta H+\frac{g _ {\ast}\pi}{360\beta^3}\mathcal I(D).
$$

Indeed $\int_0^\infty-t^2\log(1-e^{-t})dt=\pi^4/45$. Optimizing in $\beta>0$ gives

$$
S\le\frac43\left(\frac{g _ {\ast}\pi\mathcal I(D)}{120}\right)^{1/4}H^{3/4}.
$$

Consequently 04 would give $S=O(g _ {\ast}^{1/4} A^{3/4})$ for fully dynamical, nonspherical, self-gravitating collisionless radiation in this class. It would also imply the more local bound $\mathrm{Vol} _ {\rm rays}\lbrace W<\lambda\rbrace \le C\lambda^3$ on **any** section, with ray measure $dV _ \Sigma d\Omega_n$. The entropy claim alone does not imply 04. Populating test rays would generally alter the geometry.

This is a statement about kinetic entropy. It places no established bound on computation, entanglement, arbitrary quantum states, or the information in a black hole.

## Evidence and objections

- In flat spacetime the integral is independent of radius. [Calculations and adversarial models](optical-notes.md) explain why the factor $j _ {\ast}/j$ is present. No assumption that flat space maximizes the integral is made.
- [A plane-wave calculation](wave.md) gives a proposed absolute bound for arbitrary smooth profiles satisfying the patch hypotheses, even with rotating polarization. These patches supply exact local tests. Global plane waves do not belong to the asymptotically flat class.
- [A static spherical calculation](static.md) gives an absolute bound on centered diamonds even in the presence of circular photon orbits. A monotonic combination of the lapse and radial pressure limits outward narrowing of the optical radius. It does not require the light to disperse globally.
- [An exact two-dimensional reduction](scattering.md) turns the time-dependent spherical test into an overlap integral. A sequence of small-cost rays alone would be insufficient. How many of them survive both boundaries is the issue.
- [Counting first turns](turns.md) gives a second exact test for centered spherical diamonds with a uniform gap. Every sufficiently cheap ray must reverse radial direction. Count it once, at the first turn, with density $[\partial_r(N/r)] _ +\thinspace dt\thinspace dr$. A moving section gives a new sufficient sign condition that recovers the static bound. Two time derivatives in that condition remain uncontrolled in general.
- [A curvature integral](product.md) recovers the exact product of the two endpoint costs from boundary factors and the area between a ray and the waist. It permits multiple turns. A logarithmic bound on that integral after the boundary correction would suffice, with a strict exponent below $1/2$.
- [Null momentum flux](flux.md) and [weighted currents](transport.md) give a [signed interior estimate](interior.md). Its exact remainder is the [angular spread around a prescribed profile](angular.md). A beam cannot keep the equality profile indefinitely in a strongly gravitating region. Replacement of one beam by another at successively smaller scales is still an open issue.
- [The boundary-cone test](cone-test.md) controls centered dynamical spherical diamonds by affine stretch on just one cone. The direct argument reaches compactness uniformly below $5/7$. A [new transverse moment estimate](moments.md) raises this to $55/63$ without additional pressure restrictions. Using the stress determinant, [a weighted version with an exact certificate](coupled.md) covers compactness up to and including $8/9$. With specified pressure restrictions in the high-compactness region the transverse comparison also handles $9/10$, inclusively. A [stationary algebraic obstruction](barrier.md) explains why tuning this pointwise proof alone cannot cover arbitrary compactness. It supplies no spacetime counterexample. These are sufficient conditions from working proofs. An [alternative redshift test](dynamic.md) isolates the first outward segment of each ray.
- [An integral refinement and a countertest](width.md) isolate the one-sided estimate that can fail even on an escaping generator with a regular past vertex.
- [A pressure and Weyl curvature identity](pressure.md) converts the spherical boundary test into a signed curvature estimate across radial scales.
- [Conformal counterexamples](conformal.md) disprove a broader local version based only on null convergence, expanding boundaries and regular tips. Enforcing nontrapping on the boundary restores a uniform estimate for the spatially flat FLRW model. The counterexamples violate the field and global assumptions of 04.
- [A trace-free family with tension](tension.md) has regular tips, dominant energy and untrapped spheres throughout the diamond, yet the integral diverges along the family. Its radial pressure excludes a Vlasov realization. In the [scalar-flat conformal spherical class](scalar-flat.md) a [fixed stress margin](no-tension.md) restores a uniform bound. A [two-sided estimate](sharp.md) detects divergence by the values of $1-2M/r$ on three spheres and gives matching order $1/\kappa$ as the stress margin $\kappa$ tends to zero. The gas in 04 satisfies the strongest margin $\kappa=1$. Conformal flatness is an additional assumption throughout this comparison.
- [A proposed proof of 03](gap.md) supplies a much weaker compactness bound in that class. It limits the width of both strips but leaves the multiscale overlap problem open.
- [An annular length estimate](diamond.md) gives the entropy scaling on polar balls in the two-sided spherical class of 03, without assuming a pointwise gap. That directly checks a consequence for centered diamonds with such a section. It does **not** prove the proposed ray inequality there.
- [Bousso, Freivogel and Leichenauer, §§2–6](https://arxiv.org/pdf/1003.3012) already studied the stronger entropy power, gave counterexamples in other settings, and proposed it for weakly gravitating static systems. Their collapsing dust, anti-de Sitter, cosmological and black-hole examples do not supply the complete scattering histories required here. [Flanagan, Marolf and Wald](https://arxiv.org/abs/hep-th/9908070) develop classical area bounds under entropy assumptions. The target here concerns the optical phase volume of **all** crossing rays, including in vacuum.
- The principal danger is lensing that aligns the directions of low entry and exit cost on a set of appreciable measure. The sign of expansion controls area along the boundary. It does not control the angular scattering map through the interior. A long optical throat, nearly conjugate generator or highly sheared vacuum wave is a better stress test than another weak spherical cloud.

The primary literature search of 17–18 December 2026 covered light-sheet entropy bounds, high-entropy initial data, causal diamonds, relativistic redshift, photon surfaces and measures on the space of rays. The exact two-end inequality has not been identified in that search. A priority check remains open.
