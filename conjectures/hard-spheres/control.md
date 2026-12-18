# A solvable control with a deceptively similar width

Remove velocities. Let the number of changed labels start at $m$ and jump from $j$ to $j+1$ at rate

$$
2\nu j(N-j)/(N-1),\qquad 1\le j<N,\qquad \nu>0.
$$

This is a stochastic epidemic with no recovery and homogeneous pair rates. The calculation below concerns this comparison chain only. It is useful because one statistic from it almost agrees with the mechanical prediction.

The time to reach $k=\lceil (1-q)N\rceil$ changed labels has the representation

$$
2\nu T(q)=(1-1/N)\sum _ {j=m}^{k-1} E_j\left(\frac1j+\frac1{N-j}\right)
$$

with independent unit exponentials. The second sum has variance $O_q(1/N)$ and tends to $-\log q$ when $m=o(N)$. The first sum is the corresponding hitting time of the pure birth process with rate $j$ starting from $m$. For a single ancestor its population at time $t$ has the geometric law on the positive integers with success probability $e^{-t}$, by substitution in the forward equations. The nonnegative martingale of population times $e^{-t}$ therefore tends almost surely to a unit exponential in law. Starting with $m$ independent ancestors gives an almost sure limit $A_m$ with the gamma law of shape $m$ and unit rate. Evaluating along the hitting times gives $\log k-\log A_m+o(1)$ for fixed $m$. For diverging $m=o(N)$ the first sum differs from $\log(k/m)$ by a quantity tending to zero in mean square, by comparing the harmonic sum with its integral and using the sum of $j^{-2}$.

It follows that at fixed $m$,

$$
2\nu T(q)-\log N\Longrightarrow\log((1-q)/q)-\log A_m.
$$

The same $A_m$ works for every fixed finite collection of levels. For growing $m=o(N)$ replace $\log N$ by $\log(N/m)$ and remove the random term. This is exactly what the one-type version of the two trees gives. For F the number of particles divided by two, starting with $2m$ particles, jumps up by one at rate $2\nu$ times its current value. For B the population is a pure birth process at that same per-capita rate, started from one. Thus $h=c=1$, $\lambda=2\nu$ and $\Phi(z)=1/(1+z)$.

At the mean Maxwell collision rate $\nu=4\sqrt\pi$, the time to go from 80% survival to 20% is asymptotically $\log(16)/(8\sqrt\pi)=0.1955332\ldots$. The numerical approximation from the velocity-dependent trees is $0.1960194$. Their relative difference is about a quarter of one percent. Seeing a width near 0.2 is weak evidence for the specific trees. The [speed contrast](contrast.md) has zero effect in the comparison chain, making it a more discriminating mechanism test.
