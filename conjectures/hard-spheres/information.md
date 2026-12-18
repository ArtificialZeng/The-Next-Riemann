# An exact bridge from reversible mechanics to predictability

The calculations in §§1–2 are finite statements for deterministic systems with independent inputs conditional on a shared environment. They apply to the hard-sphere history in [08](proposal.md). The limits in §3 are conditional on 08.

## 1. The distribution of interaction orders

Let $X$ consist of the common initial positions and a uniform target label, independent of the initial velocities $V=(V_1,\ldots,V_N)$. Conditional on $X$ the velocities are independent. Write $Y=F(X,V)$ for the target's full history to time $t$, and $Y^{(m)}$ for its history after a uniformly random set of $m$ velocities has been independently resampled. Include all labels among the eligible velocities, including the target. Histories are measurable, for instance by recording positions and right-continuous velocities at rational times and the endpoint. Set

$$
p_m=\Pr(Y=Y^{(m)})=\mathbb E S _ {N,m}(t),\qquad p_0=1 .
$$

**Finite identity.** There exists a unique probability law of an integer $K _ {N,t}\in\lbrace 0,\ldots,N\rbrace$ such that

$$
\boxed{\quad
p_m=\mathbb E\left[\frac{\binom{N-K _ {N,t}}{m}}{\binom Nm}\right]\qquad(0\le m\le N).
\quad} \tag{1}
$$

Equivalently, if inputs are refreshed independently with probability $q$, the exact agreement probability is $\mathbb E(1-q)^{K _ {N,t}}$. The integer is an **order in the orthogonal decomposition** of the output. It need not count the particles that physically collided with the target.

First partition the history space into finitely many measurable cells. Represent the output as the corresponding standard unit vector $U$. Let $E_i$ average out velocity $i$ with the other velocities and $X$ fixed. These are commuting orthogonal projections. Decompose

$$
U=\sum _ {J\subseteq[N]} U_J,\qquad
U_J=\prod _ {i\in J}(I-E_i)\prod _ {i\notin J}E_i U.
$$

The components are orthogonal. Their expected squared norms sum to one. When a fixed set $R$ is refreshed, agreement probability is the expected inner product before and after, hence $\sum _ {J\cap R=\varnothing}\mathbb E\Vert U_J\Vert ^2$. Average over sets $R$ of size $m$ and group by $|J|$ to get (1) for the partition. Refine through a sequence of finite partitions separating histories. Each agreement probability decreases to exact agreement. The system (1) is triangular with nonzero diagonal when read from $m=N$ down to zero. Thus its coefficients converge, retaining nonnegativity and total mass. This also proves uniqueness. For the velocity history in 08, refreshing the target's velocity destroys agreement almost surely, so $K _ {N,t}\ge1$ almost surely.

Consequences include the following exact constraints:

$$
\mathbb E K _ {N,t}=N(1-p_1),\qquad
\mathbb E[K _ {N,t}(K _ {N,t}-1)]=N(N-1)(1-2p_1+p_2).
$$

The first is also the expected number of changed labels caused by redrawing one velocity. More generally $(-1)^j\Delta^j p_m\ge0$ for all admissible $j,m$, by sampling distinct inputs without replacement. The event of avoiding $K$ marked inputs for $m$ draws and then hitting marked inputs on all the next $j$ draws has exactly that probability by inclusion-exclusion. Any proposed limiting curve must pass these inequalities.

## 2. Unlimited computation with missing data

Suppose a forecaster receives the initial positions, the target identity, the missing set and all remaining velocities. Let $P _ {\ast}$ be the supremal probability of guessing the entire exact history. Conditional on these data, let the atoms of the law of $Y$ have masses $a_j$, possibly with additional continuous mass. Two independent completions agree with probability $\sum_j a_j^2$ and any single guess succeeds with probability at most $\sqrt{\sum_j a_j^2}$. Guessing from an independent completion achieves the collision probability, and a deterministic guess can do at least as well in supremum by fixing the auxiliary randomness. Consequently

$$
p_m\le P _ {\ast}\le\sqrt{p_m}.
$$

Thus 08 would yield an information limit even for unlimited computation. By monotonicity in time one can first take the large-system limit at fixed centered time $s$, then send $s$ to either infinity. Before the window the optimal probability tends to one, and after it tends to zero. This uses the entire exact history, which differs from a macroscopic forecast of density or temperature.

## 3. Two scaling limits forced by the two trees

Write $\Psi_F(z)=\mathbb E e^{-z W_F}$ and $\Phi(z)=\mathbb E e^{-z W_B}$. At $t_N=(\log N+s)/\lambda$, (1) and the fixed $m$ prediction in 08 imply

$$
\frac{K _ {N,t_N}}{N}\Longrightarrow
1-\Psi_F\left(\frac{e^s W_B}{2c}\right)^2. \tag{2}
$$

Indeed the ratio in (1) differs from $(1-K/N)^m$ uniformly by at most the probability of a repeated label in $m$ draws with replacement, at most $m(m-1)/(2N)$. The proposed limit of $p_m$ for each fixed $m$ is

$$
\mathbb E e^{-e^s W_B A_m/c}
=\mathbb E\left[\Psi_F(e^s W_B/(2c))^{2m}\right].
$$

Moments on the compact interval determine the law. In particular the forward law sets the random clock for the *fraction* of changed histories in a run, but the backward law supplies the randomness of the limiting *order* across the orthogonal decomposition.

At any $m_N\to\infty$ with $m_N/N\to0$, set $t_N=(\log(N/m_N)+s)/\lambda$. The many-change prediction implies

$$
\frac{m_N}{N} K _ {N,t_N}\Longrightarrow \frac{e^s}{c} W_B. \tag{3}
$$

To verify this for a fixed $a>0$, refresh $j_N=\lfloor a m_N\rfloor$ inputs instead. The same observation time corresponds to $s+\log a+o(1)$. Monotonicity in time and continuity allow the small shift. For $m_N K/N\le L$ the product of factors $1-K/(N-i)$ for $0\le i<j_N$ differs from $\exp(-a m_N K/N)$ by $o(1)$ uniformly, by expanding the logarithm. Outside that set both terms are bounded by $\exp(-a L/2)$ eventually, including zero when avoiding the marked labels is impossible. Take $L\to\infty$ and apply continuity of Laplace transforms. In particular, at any diverging time with $e^{\lambda t_N}=o(N)$, the proposal gives $e^{-\lambda t_N}K _ {N,t_N}\Rightarrow W_B/c$ by taking $m_N=\lfloor N e^{-\lambda t_N}\rfloor$ and using the same time sandwich.

These consequences provide new ways to test 08. They are logical consequences, so agreement with them would not count as independent empirical confirmation from the same data.

## 4. Why entropy rate alone misses the phenomenon

Take $N$ independent two-sided fair-bit tapes and the same observable in three reversible systems, the current bit on a uniformly chosen tape. In the identity system the observed history is constant in time. In the product of shifts it is a stream of independent bits. For a history of length $L$ the mass at order zero equals the probability of agreement after redrawing the observed tape. This is $1/2$ for the identity and $2^{-L}$ for the shift. All remaining mass lies at order one. If half the tapes shift and half stay fixed, the probabilities average. The support of the order stays inside $\lbrace 0,1\rbrace$.

For a stronger comparison take $N\ge2$ and read the parity of the $N$ current bits in the product shift. The history is still a stream of independent fair bits. At length $L$ every nonempty refresh yields agreement probability $2^{-L}$. The order law has mass $2^{-L}$ at zero and the rest at $N$.

To make the comparison with the **same** first-coordinate observable, use the reversible map on the full tapes $x' _ j=B x _ {j+1}$, where $j$ indexes time slots and each $x_j$ holds $N$ bits. Over the binary field put $B=I+e_1(0,1,\ldots,1)$, an involution. The first bit is followed by parity of the next slot. All output bits are independent fair bits as before. Refreshing a tape other than the first preserves the first two outputs with probability $1/2$ instead of one. At $L=2$ the four orthogonal characters are the constant, first bit, next parity and their product, each of squared weight $1/4$ in the cell encoding. Their supports have sizes $0,1,N,N$, since a tape contributes even if it enters through two different time slots. At length $L$ the order masses at $0,1,N$ are $2^{-L}$, $2^{-\lfloor L/2\rfloor}-2^{-L}$ and $1-2^{-\lfloor L/2\rfloor}$, by grouping characters according to whether they use any parity slots.

These comparisons leave the observation law unchanged in the mixed versus unmixed shifts. The sensitivity to a specified physical intervention differs. The order is invariant under relabeling the tapes, invertible changes within individual tapes and injective recoding of the readout. It is not invariant under redefinitions that mix the physical input units. In the gas, the input units are independently prepared labeled particle velocities.
