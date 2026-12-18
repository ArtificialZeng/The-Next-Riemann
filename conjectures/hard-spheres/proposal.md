# How long does a reversible world remember one changed velocity?

**Candidate 08 · 18 December 2026. An unproved prediction for Newtonian hard spheres.** This version records the predictions before looking at any direct numerical experiment. Physical time is measured in a unit torus, with unit mass and temperature. No fitting constants enter the proposed law.

Prepare two identical gases at equilibrium. Redraw one initial velocity in the second gas. The two gases have exactly the same probability law at every time. Looking at either gas alone, even with perfect knowledge of its equilibrium distribution, cannot tell us when their histories cease to agree. The question here concerns the joint evolution.

**I predict that the loss of agreement has a deterministic shape and a random time of arrival. Both are set by a single elastic collision, used in two different ways.** In particular the time at which a positive fraction of the gas has changed should grow logarithmically with particle number, and the fluctuations around that time should stay of order one.

## Experiment

Put $N$ labeled hard spheres of diameter $N^{-1/2}$ in the flat three-dimensional unit torus. Positions are uniform subject to disjoint interiors. Velocities are independent with standard Gaussian law $M$ in three dimensions. For a uniformly chosen set of $m$ labels, independently redraw their velocities from $M$ in the second copy. All other data agree. Evolve both by the deterministic, equal-mass, elastic hard-sphere flow. The two copies never interact.

A label survives to $t$ if its full position and velocity trajectory agrees in both copies throughout $[0,t]$. Write $S _ {N,m}(t)$ for the fraction of survivors. There is no tolerance parameter. A grazing collision or a simultaneous collision belongs to an exceptional set of equilibrium probability zero. This observable concerns the causal history of a particle. It does not imply that a coarse macroscopic measurement can distinguish the two gases.

## Two branching laws defined by one collision kernel

Write $d\omega$ for **area measure** on the unit sphere, $a=(v-w)\cdot\omega$,

$$
dK_v(w,\omega)=a _ +\thinspace M(dw)d\omega,\quad
\nu(v)=\int dK_v=\pi\int |v-w| M(dw),\quad
v'=v-a\omega,\quad w'=w+a\omega .
$$

Each particle of velocity $v$ waits an exponential time of rate $\nu(v)$ and samples $(w,\omega)$ from $dK_v/\nu(v)$. Define two continuous-time branching processes with independent descendants.

| Process | Replacement |
|---|---|
| Forward, F | Replace $v$ by three particles of velocities $v',w',w$. |
| Backward, B | Use **twice** the clock rate. Replace $v$ by $v',w'$ or by $v,w$, with equal probability. |

They have the same first-moment generator

$$
Lh(v)=\int [h(v')+h(w')+h(w)-h(v)]\thinspace dK_v.
$$

Use the top spectral value $\lambda$ on $L^2(M)$ and a positive eigenfunction $h$ normalized by $\int h\thinspace dM=1$. Put $c=\int h^2\thinspace dM$. For either tree started at velocity $v$ let $W_F(v)$ or $W_B(v)$ be the limit of $e^{-\lambda t}\sum _ {j}h(v_j(t))$. Write $W_F,W_B$ without arguments for a single starting velocity drawn from $M$. All copies on the right sides below are independent unless conditioned explicitly. The analytic requirements on these definitions are examined in the accompanying notes.

Put

$$
A_m=\tfrac12\sum _ {i=1}^{2m} W _ {F,i},\qquad
\Phi(z)=\mathbb E e^{-zW_B}.
$$

## The conjecture

For every fixed integer $m\ge1$, as $N\to\infty$,

$$
\boxed{\quad
S _ {N,m}\left(\frac{\log N+s}{\lambda}\right)
\ \Longrightarrow\
\Phi\left(\frac{e^s A_m}{c}\right)
\quad}
$$

jointly at every finite list of real $s$. The **same** $A_m$ is used at all times in an experiment. If the number of changes tends to infinity with $m/N\to0$, I predict instead

$$
S _ {N,m}\left(\frac{\log(N/m)+s}{\lambda}\right)
\ \longrightarrow\ \Phi(e^s/c)
$$

in probability. Both predictions can fail. A different logarithmic coefficient, a second random shape parameter, or a nonvanishing shift between the two regimes would be decisive.

### Measurable consequences

Let $T _ {N,m}(q)$ be the first time the surviving fraction is at most $q\in(0,1)$.

* **Timing.** For fixed $m$, the centered time $\lambda T _ {N,m}(q)-\log N$ should converge in law to $\log(c\Phi^{-1}(q))-\log A_m$.
* **Shape.** In the same run the difference $\lambda[T _ {N,m}(q_2)-T _ {N,m}(q_1)]$ for $q_2<q_1$ should converge in probability to $\log(\Phi^{-1}(q_2)/\Phi^{-1}(q_1))$. Timing randomness cancels.
* **Which inputs matter?** There is a second formulation in terms of the orthogonal decomposition of a particle history into interactions among initial velocities. It predicts an entire limiting distribution of interaction orders from macroscopic histories. The derivation and the exact meaning of the order are in the companion note.

The conjecture is about disruption caused by an order-one change of a single velocity. It asserts neither a Lyapunov exponent for infinitesimal perturbations nor growth of thermodynamic entropy at equilibrium. Within the model, the two separate phase-space laws remain stationary. Establishing the joint law at the amplification time is the problem.
