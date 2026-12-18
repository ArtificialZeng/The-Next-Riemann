# A test equivalent to the whole conjecture

The order of one history in [the finite decomposition](information.md) recovers a **mean** survival fraction. Can we recover the randomness of the time of arrival? Yes. It takes several targets, even with the same set of missing inputs. The following equivalence is an argument about probability laws. It assumes no collision approximation.

## All time correlations

Fix any list $s_1,\ldots,s_r$ with repetitions allowed. Sample $r$ target labels independently **with replacement**, independently of both gases. Now take a single vector output consisting of target $i$'s history to time $t_i$. The shared data include the target indices. Use the finite identity to define the order $K^{[r]}$ of this vector. Use the same set of refreshed velocities for all coordinates. For every $0\le j\le N$,

$$
\mathbb E\prod _ {i=1}^r S _ {N,j}(t_i)=
\mathbb E \frac{\binom{N-K^{[r]}}{j}}{\binom Nj}.
\tag{1}
$$

Indeed, conditional on both histories of the entire gas, each random label hits the corresponding set of survivors with probability $S _ {N,j}(t_i)$ independently. The order distribution depends on the times, not on $j$.

**Fixed number of changes.** The first part of [08](proposal.md), for all fixed positive integers $m$, is equivalent to the following assertion for every such list, at $t_i=(\log N+s_i)/\lambda$,

$$
K^{[r]}/N \ \Longrightarrow\
1-\Psi_F\left(\frac{\sum _ {i=1}^r e^{s_i}W _ {B,i}}{2c}\right)^2 .
\tag{2}
$$

Here the $W _ {B,i}$ are independent. To prove this, replace the right side of (1) by the $j$-th moment of $1-K^{[r]}/N$ with error at most $j(j-1)/(2N)$. In the proposed limiting left side integrate the independent backward variables first and the shared $A_j$ second. The result is the $j$-th moment of the square on the right side of (2). Knowing (1) for all fixed $j$ determines the weak limit of a variable on $[0,1]$. Conversely, knowing (2) for every list gives every mixed moment of the survival fractions by repeating entries in the list. Polynomial approximation on the compact cube gives joint convergence.

**Many changes.** The second part of 08 is equivalent to the next assertion for every $m=m_N\to\infty$ with $m/N\to0$, now at $t_i=(\log(N/m)+s_i)/\lambda$,

$$
\frac{m}{N}K^{[r]}\ \Longrightarrow\
\frac{1}{c}\sum _ {i=1}^r e^{s_i} W _ {B,i} .
\tag{3}
$$

Use (1) with $j=\lfloor a m\rfloor$ for any fixed $a>0$. The uniform exponential approximation in [§3](information.md) applies unchanged to the combined output. Monotonicity handles the $o(1)$ shifts of the times. The left side tends to $\prod_i\Phi(a e^{s_i}/c)$ under 08, the Laplace transform in (3). In reverse, taking $a=1$ and using the lists $(s)$ and $(s,s)$ already gives convergence to a constant in mean square. In particular the repeated two-target test is necessary and sufficient together with the one-target test in this regime.

Equation (2) tests the shared random time shift. Fitting a curve to the mean in a single experiment cannot test it. Different lists define different decompositions. No assertion is made about coupling their orders.

## The best possible prediction

A two-copy agreement probability alone cannot give the optimal success probability for guessing an exact output. The distributions $(1/2,1/2)$ and $(2/3,1/6,1/6)$ have the same sum of squared probabilities and different largest atoms. Additional copies give arbitrarily close bounds. Given the same available data $D$ as in [§2](information.md), let $C_k(D)$ be the probability that $k$ independent completions all yield identical target histories, for $k\ge2$. If the largest atom has mass $b(D)$, with zero for an atomless law, then

$$
b(D)^k \le C_k(D)=\sum_j a_j(D)^k\le b(D)^{k-1}.
$$

Thus

$$
\mathbb E C_k(D)^{1/(k-1)}
\le P _ {\ast} =\mathbb E b(D)\le \mathbb E C_k(D)^{1/k}.
$$

Both bounds converge to $P _ {\ast}$ by domination. To justify measurability one may encode the history injectively into a Borel subset of $[0,1]$. Conditional quantiles at countably many rational levels enumerate all positive atoms, since each jump covers an interval. Their masses are measurable by shrinking neighborhoods. A measurable guess can attain the supremum up to any positive error. Equivalently the difference of the two bounds is at most $\max _ {0\le x\le1}(x^{1/k}-x^{1/(k-1)})=(1-1/k)^{k-1}/k$.

The roots must be taken **before** averaging over the given data. Neither the mean two-copy probability nor its powers in (1) determine these conditional probabilities. A law for many independent completions of one partly specified gas remains open here. This caveat matters if the conjecture is used to discuss the power of an ideal forecaster.
