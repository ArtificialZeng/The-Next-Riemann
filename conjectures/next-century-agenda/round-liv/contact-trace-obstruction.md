# Hard-sphere contact traces are not controlled by even full bulk chaos

## Carrier and theorem

On the unit volume flat three-torus, take $N$ labeled hard spheres of diameter $\varepsilon=N^{-1/2}$ (large $N$). Legal configurations satisfy $d(x_i,x_j)\ge\varepsilon$. Write $Z_N$ for the volume of the legal set, where this notation keeps $\varepsilon$ fixed even when comparing $Z_{N-2}$. Take the reference probability $P_N$: uniform legal positions and independent Gaussian velocities $M_T(v)=(2\pi T)^{-3/2}\exp(-|v|^2/(2T)),\,T>0$. This is the equilibrium probability of hard-sphere flow. All dynamics and traces below refer to regular binary collisions; multiple or grazing contact strata are excluded from the incoming surface-flux measure. This is not a new ergodicity assertion.

**Theorem.** There are smooth up-to-simple-contact exchangeable probabilities $Q_N$ with exactly the same one-particle law $dx\,M_T(v)dv$, with $d_{\mathrm{TV}}(Q_N,P_N)\to0$ and both relative entropies tending to zero, whose initial incoming collision activities per particle have any prescribed multiplicative enhancement $1+a>1$ in the limit. The enhancement can even diverge at an arbitrarily prescribed rate. For fixed $a$, the entire incoming marked boundary measure is multiplied at each $N$ by one common factor tending to $1+a$. Specular trace compatibility holds. In particular neither exact one-point Boltzmann entropy nor full $N$-body total variation determines the initial collision activity.

## Construction and uniform contact density bound

Choose $0<\delta\ll\varepsilon$ and a smooth radial cutoff $\chi(d)$ equal to one near $d=\varepsilon$, zero at and beyond $\varepsilon+\delta$, with values in $[0,1]$. It can be defined using smooth local distance in this small annulus, constant away from it. Set
$$
 B_N=1-\prod_{i<j}(1-\chi(d(x_i,x_j))),\qquad p_N=E_{P_N}B_N,
 \qquad \frac{dQ_N}{dP_N}=\frac{1+a_N B_N}{1+a_Np_N},
$$
where $a_N\ge0$ will be chosen. The density is translation invariant, exchangeable and depends only on positions; all velocity variables remain independent Maxwellians, even conditional on positions. Consequently the one-particle marginal under $Q_N$ is **exactly** uniform-position Maxwellian, not merely asymptotic. At every regular binary contact $B_N=1$. Reflection changes normal relative velocity and preserves its kinetic energy, hence the product Maxwellian; the position multiplier is unchanged. The boundary traces thus obey specular matching. The measure is not generally stationary.

For a given legal displacement $z=x_2-x_1$, the remaining $N-2$ legal centers have law uniform on their legal set before imposing compatibility with the new pair. For each such background, the free volume for $x_1$ and $x_2=x_1+z$ is between $1-2(N-2)v_3\varepsilon^3$ and 1, where $v_3=4\pi/3$. Indeed the forbidden set is covered by the balls of radius $\varepsilon$ around the other centers and their translates by $-z$. Their union has at most the sum of the volumes. Averaging gives a function $A_N(z)$ with these same bounds. By translation invariance the density of displacement is
$$
 g_N(z)=\frac{Z_{N-2}}{Z_N}A_N(z)\mathbf1_{\{|z|\ge\varepsilon\}},
 \qquad Z_N/Z_{N-2}=\int_{|z|\ge\varepsilon}A_N(z)\,dz.
$$
Thus $1-(2N-3)v_3\varepsilon^3\le Z_N/Z_{N-2}\le1$ (the lower bound follows by multiplying the separate volume bounds), and uniformly **right up to contact from the legal side**,
$$
             g_N(z)=1+O(N\varepsilon^3)=1+O(N^{-1/2}).
$$
Dominated convergence in the background positions and free placement variable gives the legal trace at every fixed allowable displacement direction; tangencies of the placement balls are null. The argument does not condition on an event of positive contact probability, which would be incorrect.

The probability of the coating is bounded using the union of pair shells:
$$
 p_N\le P_N(B_N>0)
 \le {N\choose2}\sup g_N\,\frac{4\pi}{3}
           ((\varepsilon+\delta)^3-\varepsilon^3)
 \le C N^2\varepsilon^2\delta=C N\delta
$$
for $\delta\le\varepsilon$ and large $N$. The same bound holds for the coating indicator. In particular $\delta=N^{-3}$ gives $O(N^{-2})$ for fixed $a_N=a$.

## Bulk distances, including a diverging contact multiplier

Directly
$$
 d_{\rm TV}(Q_N,P_N)=\frac{a_N E|B_N-p_N|}{2(1+a_Np_N)}
                    \le\frac{a_Np_N}{1+a_Np_N}.
$$
Since $0\le B_N\le1$, writing $r=(1+a_NB_N)/(1+a_Np_N)$ gives
$$
 H(P_N\mid Q_N)=\log(1+a_Np_N)-E_{P_N}\log(1+a_NB_N)
 \le a_Np_N .
$$
For $H(Q_N\mid P_N)=E_P r\log r$, drop the negative term $-\log(1+a_Np_N)$ and use the fact that $\log(1+a_N B_N)$ vanishes off the coating. Thus
$$
 H(Q_N\mid P_N)\le
 \frac{(1+a_N)P_N(B_N>0)\log(1+a_N)}{1+a_Np_N}.
$$
These estimates prove full-law convergence for fixed $a_N=a$. For arbitrary finite $a_N\to\infty$ choose $\delta_N=N^{-3}(1+a_N)^{-3}$; the probability bound and $\log(1+a_N)\le a_N$ show both entropy errors and TV are $O(N^{-2})$ or smaller. All measures are regular for each fixed $N$; their derivatives are not uniformly controlled in the shrinking layer. Marginalization and a common measurable evolution preserve the TV upper bound (apply the definition to preimages), so no bounded bulk expectation separates the ensembles at any common time by more than twice its sup norm times TV. This does not bound their collision counts, an unbounded singular observable.

## Exact initial flux

Use the per-particle expected instantaneous number of **unordered incoming collisions**, not twice that count for the number of participating particles. For a fixed pair let normal $\omega=z/\varepsilon$, and relative velocity $v_2-v_1$. Surface flux in these coordinates is $\varepsilon^2 (-(v_2-v_1)\cdot\omega)_+\,d\omega$, with $d\omega$ surface area on the unit sphere. This follows by a radial change of variable in the excluded-pair displacement coordinates: the radial speed is the normal relative velocity. The incoming trace density includes the contact value $g_N(\varepsilon\omega)$. Equivalently applying the boundary transport formula in the full configuration space gives the same factor; the configuration-space surface Jacobian and its unit normal speed cancel the relative-coordinate normalization. The expected positive part of a centered one-dimensional normal of variance $2T$ is $\sqrt{T/\pi}$, by direct Gaussian integration.

Hence
$$
 J_N(P_N)=\frac{N-1}{2}\varepsilon^2\sqrt{T/\pi}
                \int_{S^2} g_N(\varepsilon\omega)\,d\omega
 \longrightarrow 2\sqrt{\pi T},
 \qquad
 J_N(Q_N)=\frac{1+a_N}{1+a_Np_N}\,J_N(P_N).
$$
The last equality holds **exactly at each $N$**, and also with any bounded measurable velocity/normal/contact mark inside the same integral. The multiplier follows from $B_N=1$ on every contact face, not from an approximate factorization. This proves the theorem, including $J_N(Q_N)/(1+a_N)\to2\sqrt{\pi T}$ for diverging $a_N$. Traces are the classical smooth one-sided incoming traces for these initial laws. They are not values of the bulk density alone as an $L^1$ equivalence class.

## Boundaries and comparison with actual kinetic derivation

At these Maxwellian initial velocities, the signed gain-minus-loss collision production balances; we have proved separation for **incoming unsigned contact activity and its marks**, not differing signed Boltzmann generators, entropy dissipation, or a positive-time integrated limit. The one-particle collision rate computed from the same product marginal is identical, whereas the **actual** incoming rate is deliberately different. Do not say the actual one-particle collision activity is identical in this example. The coating is an $N$-dependent correlated initial perturbation, not a factorized-exclusion datum. [Deng–Hani–Ma 2408.07818v4](https://arxiv.org/abs/2408.07818v4) and [2503.01800](https://arxiv.org/abs/2503.01800) use hypotheses controlling initial correlations and a regular Boltzmann solution; the theorem does not violate their time-integrated derivation. See [Deng–Jiang–Wu 2611.20208](https://arxiv.org/abs/2611.20208) for short-range repulsive potentials, [Denlinger 1707.02274](https://arxiv.org/abs/1707.02274) for trajectory-dependent factorization/correlations, [Bodineau et al. 2201.04514](https://arxiv.org/abs/2201.04514) for equilibrium fluctuations. A valid uniform-through-zero law must require a trace topology or order of limits that removes this boundary layer; replacing trace control by bulk chaos, even full relative entropy convergence, is false.

The verifier checks exact finite cyclic exclusion analogues and the rational coating-distance and volume estimates. It is not a computer integration of the hard-sphere configuration manifold; the uniform analytic union-bound proof establishes the continuum result.
