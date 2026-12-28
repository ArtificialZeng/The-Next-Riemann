# Identical all-time bulk laws and genuine one-event fluxes, separated collision histories

Unconditional finite-$N$ stochastic calibration. These are spatial streaming pair-jump processes with elastic velocity swaps, not geometrically local hard spheres. They isolate a missing history mark even when **every equal-time physical marginal and every averaged incoming genuine rate** agrees. No claim of hard-sphere dynamical realization.

Let even $N\ge4$, $L\ge2$, rates $\lambda,\nu_s>0$. Each particle has position $x_i\in\mathbb Z/L$, velocity $v_i=\pm1$. Independent rate $\nu_s$ clocks move $x_i$ by $v_i$ mod $L$, and lift displacement as sum of increments. Each unordered pair-clock ring swaps the two velocities, an equal-mass elastic exchange conserving signed momentum and quadratic energy. It acts at arbitrary positions. A scheduled ring is not necessarily a genuine collision: the latter requires $v_i\ne v_j$.

Model C: each edge independent Poisson rate $\lambda/(N-1)$. Model F: choose a uniform perfect matching at start, keep it as latent Markov-state mark; only those edges ring at rate $\lambda$. Both exchangeable (averaging matching). Initial spatial coordinates independent uniform, signs iid fair, independent of clocks and matching. To make the full six-dimensional carrier, embed signs as velocities $\pm e_1$ and put two additional independent uniform cyclic position coordinates (unchanged by this dynamics); this is a discrete phase model, not a smooth continuum distribution.

## 1. Exact stationary flux agreement

Conditional on the clock/matching histories up to any deterministic time, velocities are a fixed permutation of iid signs. Positions equal independent uniform initial locations translated by signed increments determined by velocity history and stream-clock times; even conditional on those increments remain product uniform. Thus full physical fixed-time law under C and F is precisely the same product law, for every $N,t$. All fixed-time marginal entropy rates relative to this reference agree. Each tag has scheduled rate $\lambda$, averaged genuine rate $\lambda/2$. Each particular edge has average rate $\lambda/(N-1)$ in both because probability of its inclusion in uniform matching is $1/(N-1)$. In fact every bounded test of pre/post spatial and velocity coordinates, edge labels and deterministic time has the same expected single-event marked intensity: conditional physical equilibrium is the same even given the matching, and post-state a deterministic function of pre-state. Opposite-velocity restriction is allowed. This is a statement of expected intensities, not conditional future intensity after observing prior contacts.

## 2. Exact recurrence contrast

Conditional on $m$ scheduled tagged contacts in a fixed interval, C's successive partner marks iid uniform among $N-1$, from independent equal clocks and Poisson superposition; F's partner always the same. The expected distinct count, equal-partner pair count and probability of any repeat in C are respectively
$$
 (N-1)(1-(1-1/(N-1))^m),\quad
 {m\choose2}/(N-1),\quad
 1-(N-1)_m/(N-1)^m .
$$
For F (nonzero $m$), first count 1, second ${m\choose2}$, third 1 for $m\ge2$. These follow by counting occupancy, pair matches, injective sequences. Both tagged event counts are Poisson $\lambda T$; average the pair count to get $(\lambda T)^2/[2(N-1)]$ vs $(\lambda T)^2/2$. Exact $O(1/N)$ vs $O(1)$.

**Genuine incoming intensity theorem.** At first *scheduled* tag ring $\tau$ with partner $j$, condition on opposite signs. Pair $A=\{i,j\}$ then contains the two correlated opposite old bits. Future swap clocks independent. Given future permutation, the pair is opposite with probability 1 iff both those marked bits return to $A$, otherwise with probability $1/2$ (the unaffected signs independent). In F they always remain together; genuine rate $\lambda$. In C the conditional expected rate at $\tau+t$ is
$$
 \frac{\lambda}{2(N-1)}(1+p_A(t)),\quad
 p_A(t)=\frac2{N(N-1)}+\frac2N e^{-\lambda Nt/(N-1)}
                   +\frac{N-3}{N-1}e^{-2\lambda t}.
$$
To derive the return probability, follow a marked $k$-set under complete swap process, counting $r$ marked labels in its original $k$-set. Rates down/up are $d_r=\lambda r(N-2k+r)/(N-1)$, $u_r=\lambda(k-r)^2/(N-1)$ by choosing a marked site and unmarked site across the boundary. For $k=2$, the $3\times3$ generator has eigenvalues $0,-\lambda N/(N-1),-2\lambda$ by determinant expansion, stationary weights ${2\choose r}{N-2\choose2-r}/{N\choose2}$ from counting or detailed balance. The two remaining coefficients are obtained from $p_A(0)=1,\ p_A'(0)=-2\lambda(N-2)/(N-1)$. Thus the complete intensity is between $\lambda/[2(N-1)]$ and $\lambda/(N-1)$, frozen $O(1)$. We do not condition on waiting until the first actual opposite contact, which could bias histories.

For **actual genuine event sequences**, condition on conserved total plus signs $S$ in the balanced event $N/4\le S\le3N/4$. Between opposite contacts of tag its sign is constant, so number $m_o$ of opposite labels constant, total genuine hazard $\lambda m_o/(N-1)$ even when labels change. Given any collection of at most $r$ old partners, its partial hazard $\le\lambda r/(N-1)$; integrate against exponential survival to bound next genuine repeated-partner probability by $r/m_o\le4r/N$. Among first $R$ actual contacts union bound gives $\min(1,2R(R-1)/N)$. In F after an opposite contact every subsequent pair ring opposite so repeat certain. The balanced event has probability at least $1-4/N$ from $\mathrm{Var}\,S=N/4$.

## 3. Exact signed spatial–velocity return

Retain old input bit $\xi=v_i(\tau-)$ from first scheduled ring with partner $j$, no opposite restriction. It is placed at $j$. Clock-conditioned all other old bits independent centered signs, hence correlation with future $v_i$ equals marked bit return probability. Its walk generator in C is $\lambda(J-NI)/(N-1)$ with $J$ all-ones; in F rate-$\lambda$ two-state flip. Thus
$$
 E[\xi v_i(\tau+t)]=\begin{cases}(1-e^{-at})/N,& C\$1-e^{-2\lambda t})/2,&F,\end{cases}\qquad a=\lambda N/(N-1).
$$
Both conditional on recorded history, not conditioning on actual $\xi$. Stream clocks independent so analogous signed lifted displacement current is the time integral times $\nu_s$: respectively $\nu_s[t/N-(1-e^{-at})/(Na)]$ and $\nu_s[t/2-(1-e^{-2\lambda t})/(4\lambda)]$. Strictly positive for fixed $t>0$, orders $1/N$ vs 1 despite identical all-time equilibrium marginals.

## 4. Sharp arbitrary-arity contact-history separation

Fix $k$ disjoint tag-partner pairs $(a_i,b_i)$, $N\ge2k$, sets $A,B$. In both processes condition on a *positive-probability* preparation interval with those $k$ disjoint rings in specified order, no others, unrestricted streams. Record input $\xi_i$ at each $a_i$; at preparation end they sit at $b_i$. Conditional on future permutation the product $\prod \xi_i\prod v_{a_i}(t)$ has expectation 1 exactly if the marked bit set returns to $A$, otherwise zero (an independent sign appears once). In F each bit traverses independent pair, so expectation $C_k(t)=((1-e^{-2\lambda t})/2)^k$. In C invariance under permutations fixing $B$ as set makes all disjoint target $k$-sets equiprobable. Thus
$$
 C_k(t)=P(r_t=0)/{N-k\choose k}\le {N-k\choose k}^{-1}.
$$
Here $r_t$ counts marked bits still in original $B$ and uses the birth-death rates above, initial $r=k$. Fixed $k$, rates tend to pure-death $\lambda r,0$. Their finite $\ell^\infty$ operator norm difference $\le6\lambda k^2/(N-1)$ follows by direct rate subtraction; matrix Duhamel and stochastic contraction give semigroup difference $\le6\lambda k^2t/(N-1)$. The limit pure-death model is $k$ independent exponential survival clocks. Therefore for each fixed $t>0$
$$
 \lim_{N\to\infty}N^k C_k(t)=k!(1-e^{-\lambda t})^k .
$$
The same single-time physical law and expected one-event marked flux hide arbitrary-arity path correlations $N^{-k}$ versus constant. Preparation conditions are on finite events of positive probability; their probabilities need not be uniform. This is not an unconditional ensemble-wide lower bound on physical deterministic recollisions.

Compare established complete-graph interchange/exclusion [Forsström–Jonasson 1503.05734](https://arxiv.org/abs/1503.05734) and Kac program [Mischler–Mouhot 1107.3251](https://arxiv.org/abs/1107.3251), [Cortez 1606.06330](https://arxiv.org/abs/1606.06330). Repeated marks reflect differing generators, not violations of generator-specific chaos theorems. The neighboring hard-sphere trace example uses actual exclusion geometry and a different initial-law distinction. The verifier enumerates matchings, sign states, contact histories and exact exclusion chain generator Taylor coefficients; finite identities support analytical semigroup formulas.
