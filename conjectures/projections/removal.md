# Removing the last noise by trading readings

**Proposed completion of [05](05-decision.md), pending independent scrutiny.** The proof uses [the noisy result](noisy.md), [one fresh reading](one-row.md) and [control of the conditional covariance](sections.md). In particular it relies on the dimension-independent Poincaré estimate for every log-concave conditional law with bounded covariance. It compares binary experiments directly. It never assumes the noisy marginal itself is close in total variation to the exact marginal at the noise level used by the noisy result.

## 1. A bounded information measure

For any two laws of data, including known instruments, let

$$
J(f,g)=1-\int\sqrt{fg}=\tfrac12\Vert \sqrt f-\sqrt g\Vert _ 2^2 .
$$

Densities may be taken against any common dominating measure. This squared Hellinger distance is between zero and one. It decreases upon discarding information by conditional Cauchy–Schwarz. The gain on adding a fresh reading is

$$
J(\text{extended})-J(\text{past})=\int\sqrt{f _ {\rm past}g _ {\rm past}}\thinspace
J(f _ {\rm new\mid past},g _ {\rm new\mid past}). \tag{1}
$$

This follows by factoring the two densities. The independent new row is included in the reading, so the inner $J$ averages over that row.

Fix $k\sim c n^{1-1/d}$, $c>0$. Draw independent Gaussian rows of covariance $I_n/n$ as in [the conditional covariance note](sections.md), all applied to the same hidden draw. Only their variances of independent additive noise differ. Write

$$
s=n^{-4},\qquad t=2 n^{-\eta_d},\qquad
J(i,j)=J(\text{$i$ readings with standard deviation $s$ and $j$ with $t$}).
$$

Only large $n$ are used so $s<t\le1$. The order of readings does not change the experiment. For each fixed $M=O(n^{1-1/d})$ the following estimate holds uniformly for $i+j<M$ with $\gamma=1/(8d)$,

$$
0\le J(i+1,j)-J(i,j+1)
\le e_n[J(i+1,j)-J(i,j)]+b_n,\qquad
e_n\to0,\quad M b_n\to0 . \tag{2}
$$

## 2. Proof of the one-step comparison

Use (1). Except for histories of geometric-mean mass $O(n^{-5})$, both conditional laws of the hidden vector have covariance norm at most two and trace at least $n/2$ by [the conditional covariance estimate](sections.md) with $D=12$ and Cauchy–Schwarz. Their Poincaré constants are bounded by the stated log-concave input. For each good history apply [the fresh reading lemma](one-row.md) after subtracting the respective conditional mean. Outside rows of probability $O(n^{-5})$, at both noise levels and for both laws, the predictive scalar density differs from the Gaussian with its own mean and variance by at most $C n^{-1/2+\gamma}$ in the metric $\sqrt J$. The variance at the smaller noise level is in $[1/4,6]$. The means are arbitrary.

For one-dimensional Gaussians with means $m_0,m_1$ and variances $v_0,v_1$, write $J=1-e^{-B}$, where direct integration yields

$$
B=-\tfrac14\log\left(1-\frac{(v_0-v_1)^2}{(v_0+v_1)^2}\right)
 +\frac{(m_0-m_1)^2}{4(v_0+v_1)}.
$$

Adding $t^2-s^2$ to both variances leaves at least $(1-Ct^2)B$. Indeed the second term is rescaled by $(v_0+v_1)/(v_0+v_1+2(t^2-s^2))$, and in the first term the squared fraction is multiplied by the square of this factor. Its original value is uniformly bounded away from one, so use the mean value theorem and $-\log(1-x)\ge x$. Concavity of $1-e^{-B}$ gives the same lower factor on $J$. Thus the true conditional distances satisfy

$$
\sqrt{J_t}\ge (1-Ct^2)\sqrt{J_s}-C n^{-1/2+\gamma}.
$$

For $0<\alpha<1$, $(x-y) _ +^2\ge(1-\alpha)x^2-y^2/\alpha$ for $x,y\ge0$. Use $\alpha=n^{-\gamma}$, then integrate (1). This gives (2) with $e_n=C(t^2+n^{-\gamma})$ and $b_n=C(n^{-1+3\gamma}+n^{-5})$. Monotonicity uses the coupling by adding independent noise. The additive error is summable since $3\gamma<1/d$.

## 3. No concavity assumption on the information curve

The total gains of individual readings **with all others already present** need not sum to a bounded number at one fixed sample size. To avoid this issue put $m=i+j$ and telescope (2) on that diagonal. For any fixed $0<\delta<1$, put $H=\lfloor\delta k\rfloor$, $M=k+H+1$, and average over $m=k,\dots,k+H$:

```math
\begin{aligned}
0\le \sum_{m=k}^{k+H} [J(m,0)-J(0,m)]
&\le e_n\sum_{m=k}^{k+H}\sum_{i+j=m-1}
 [J(i+1,j)-J(i,j)]+(H+1)M b_n\\
&\le M e_n+(H+1)M b_n .
\end{aligned}
```

For each fixed $j$ the inner differences over all included $i$ telescope along a single interval and sum to at most one. There are at most $M$ choices of $j$. Monotonicity therefore gives

$$
J(0,k)\le J(k,0)\le J(0,k+H)+\frac{M e_n}{H+1}+M b_n . \tag{3}
$$

The last two terms vanish for each fixed $\delta$.

## 4. Identifying the two endpoints

Write the $m$ Gaussian rows as a matrix $D$ and $A=(DD^\top)^{-1/2}D$. Almost surely $D$ has full row rank and $A$ is Haar. The observer knows $D$ and can whiten the readings. At noise standard deviation $t$ this yields $AX$ plus an independent centered Gaussian with covariance $t^2(DD^\top)^{-1}$. With probability tending to one the spectrum of $DD^\top$ is in $[1/2,2]$ by [the net argument](compression.md). Thus for each such instrument the experiment is between those with isotropic noise standard deviations $t/\sqrt2$ and $\sqrt2 t$, by adding independent Gaussian noise. For either such scalar standard deviation $w$ divide observations by $\sqrt{1+w^2}$ so the normalized noise $\epsilon=w/\sqrt{1+w^2}$ is at least $n^{-\eta_d}$ eventually and tends to zero.

The [noisy result](noisy.md) gives convergence of both optimal success and the two log likelihood laws, the latter to $N(-v/2,v)$ and $N(v/2,v)$ with $v=c^d\rho/d!$ when $m\sim c n^{1-1/d}$. Consequently

$$
J(0,m)\to j(c)=1-e^{-c^d\rho/(8d!)} .
$$

Indeed the affinity is the equal-mixture expectation of $2\sqrt{p(1-p)}$ for true posterior $p$, a bounded continuous function, and the Gaussian affinity is obtained by completing the square. The known instrument has identical law under both inputs, so the joint $J$ equals the average conditional $J$. Boundedness permits averaging the convergence in probability. The same sandwich applies to the conditional success with noise $t$. Formula (3) and continuity as $\delta\downarrow0$ show $J(k,0)-J(0,k)\to0$.

## 5. From affinity to success

Generate the noise $t$ readings from the noise $s$ readings on the same rows by adding independent Gaussian noise. Under the equal mixture, denote the corresponding true posteriors by $p_t,p_s$. Then $p_t$ is the conditional expectation of $p_s$ given the coarser readings and the instrument. For $h(x)=2\sqrt{x(1-x)}$ one has $h''(x)=-1/[2(x(1-x))^{3/2}]\le-4$ in the interior. The continuous function $h+2x^2$ is concave on $[0,1]$. Hence

$$
2\thinspace\mathbb E(p_s-p_t)^2\le J(k,0)-J(0,k)\to0 .
$$

The difference in average optimal success is thus $o(1)$ since $\max(p,1-p)$ is 1-Lipschitz. It is nonnegative for **each** instrument by data processing. Markov's inequality transfers the conditional convergence in probability to the noise $s$ experiment. The conversion uses the ordering of the experiments. Affinity alone need not determine TV between arbitrary distributions.

## 6. The tiny final smoothing and the exact observation

For completeness here is an elementary shift estimate in dimension $n$. Take an isotropic log-concave input density $f$ and $M_f=\sup f$. There is a universal $C$ such that the convex set $K=\lbrace f\ge e^{-Cn}M_f\rbrace$ contains a ball of constant radius about zero, for an upper semicontinuous density version. Indeed

$$
\int (f/M_f)^{1/2}\le 2^n/M_f
$$

by comparing the midpoint with a maximizer via log-concavity and changing variables. Equivalently one may take a maximizing sequence. Thus the probability outside $K$ is at most $2^ne^{-Cn/2}$. Every unit linear functional of the input has mean zero, variance one and bounded fourth moment by the Poincaré input. Interpolation gives a positive uniform lower bound on its first absolute moment. Its positive part therefore has expectation bounded below, and Cauchy–Schwarz gives probability bounded below of exceeding a fixed positive constant. Choose $C$ large enough. In every direction the support function of $K$ exceeds that constant, which proves the ball inclusion by separation.

For any displacement $z$ small enough take $\lambda=\Vert z\Vert /(2r_0)$ where $r_0$ is that radius. The two arguments $(1-\lambda)x\pm z/2$ are convex combinations of $x$ with points in the ball. Both densities are at least $f(x)e^{-Cn\lambda}$ by log-concavity and $f(x)\le M_f$. Integration with Jacobian $(1-\lambda)^n$ gives overlap at least $(1-\lambda)^n e^{-Cn\lambda}$. Thus the TV distance from a translate is bounded by $C'n\Vert z\Vert$, increasing the constant to cover large shifts.

On a good matrix the whitened noise at level $s$ lifts to an independent ambient translation $z=A^\top(DD^\top)^{-1/2}s\xi$, with expected length at most $\sqrt{2k}s$. The shift estimate and TV contraction show the noise $s$ marginal is within $O(n\sqrt{k}s)=o(1)$ of the noiseless projection under either law. The noiseless success depends only on the Haar row space. This proves the proposed formula for $0<c<\infty$. At $c=0$ keep a smaller subspace of one at any fixed positive normalized dimension, apply monotonicity and take that dimension to zero. The statement covers $\rho=0$ as well.

## Review status

The chain is a candidate proof of the exact original formula, contingent on the arguments in the linked notes and the stated external input. No independent review or formal verification has taken place. In particular the dimension dependence in the tensor expansion, the conditional-law Fourier estimates, and the summability argument merit scrutiny. The original question is retained unchanged for comparison.
