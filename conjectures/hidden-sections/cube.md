# A numerical target in pure geometry

Let $n$ be even. Pass an independent uniformly oriented plane of dimension $n/2$ through a uniform point of the cube $[-\sqrt3,\sqrt3]^n$. Sample $V,W$ independently and uniformly on its intersection with the cube. All expectations include the plane and the original point. [Conjecture 07](07-sections.md) predicts both limits

```math
\begin{aligned}
\lim_{n\to\infty}\frac1{2n}\mathbb E\|V-W\|^2
&\in(0.47367163168043,\ 0.47367163168044),\\
\lim_{n\to\infty}\frac1n\mathbb E\sum_{j=1}^n(V_j-W_j)^4
&\in(2.801774117216,\ 2.801774117218).
\end{aligned}
```

**The intervals certify the Gaussian-channel predictions only.** A [separate proof draft](blocks.md) addresses the section limits for the cube. It awaits independent review. The second statistic uses coordinatewise powers in the original basis of the cube. It is not the squared Euclidean length raised to another power. Both statistics are uniformly Lipschitz in the normalized two-point distance on the cube, by bounded coordinates and Cauchy–Schwarz. A single discrepancy in either limit disproves 07.

## Calibration

In the comparison experiment put $U\sim\mathrm{Unif}[-1,1]$, $Y=bU+G$ with independent standard normal $G$, $b=\sqrt{3\gamma}$. Let $p$ denote the density of $Y$ and let $\varphi,\Phi$ denote the standard normal density and distribution function. Write

$$
P_j(y)=\int _ {y-b}^{y+b}z^j\varphi(z)\thinspace dz.
$$

Then $p=P_0/(2b)$ and conditional moments of $G$ are $P_j/P_0$. In the product cube the denoising problem separates. Thus the crossing equation at $k/n=1/2,t=0$ is

$$
1-\gamma m_n(\gamma)=\mathbb E(\mathbb E[G\mid Y])^2
=\int_0^\infty\frac{P_1^2}{bP_0}\thinspace dy=:J(b)=1/2 .
$$

Here $J$ decreases strictly for $b>0$. To check this let $a=\mathbb E[U\mid Y=y]$, $v=\mathrm{Var}(U\mid Y=y)$. Differentiate the Gaussian kernel to get $\partial_b p=-\partial_y(pa)$, $\partial_b(pa)=-\partial_y(p(v+a^2))$ and $\partial_y a=bv$. Integration by parts gives

$$
\partial_b\int p a^2\thinspace dy=2b\int p v^2\thinspace dy,\quad
-J'(b)=2b\mathbb E[v(1-b^2v)]>0.
$$

All derivatives and boundary terms are controlled by Gaussian tails locally in $b$ since $U$ is bounded. The variance $b^2v$ is that of a normal restricted to $[y-b,y+b]$. It is strictly below one. Indeed integrating $(z-\bar z)z\varphi(z)$ by parts, with $\bar z$ its conditional mean, subtracts two strictly positive boundary contributions from the mass. The crossing exists by the general argument in 07.

The first predicted number is $1/(2\gamma)$ at this root. For two posterior samples the scalar difference equals the difference of two conditionally independent residual normals divided by $\sqrt\gamma$, up to sign. Expanding its fourth power gives the second target

$$
F(b)=\frac1{\gamma^2}\int_0^\infty
\left(2P_4-\frac{8P_3P_1}{P_0}+\frac{6P_2^2}{P_0}\right)\frac{dy}{b}.
$$

## Reproducible interval calculation

Run [cube.py](cube.py) with Python and python-flint 0.9.0. The [run record](cube.txt) uses 200-bit ball arithmetic. The code integrates meromorphic expressions over $[0,12]$ with acb.integral. It uses $P_0=\Phi(y+b)-\Phi(y-b)$ via complementary error functions, $P_1=\varphi(y-b)-\varphi(y+b)$, and integration by parts for $P_2,P_3,P_4$. The two bracket endpoints are exact decimal rationals entered by integer division. At the lower one $J-1/2$ is positive, and at the upper one even the tail-corrected upper bound is negative.

1. In the bracket $b<2$, the event $|Y|>12$ requires $|G|>10$. Jensen bounds the omitted contribution to $J$ by $\mathbb E[G^2\mathbf 1 _ {|G|>10}]\le2(10+1/10)\varphi(10)<10^{-20}$. For $F$ the fourth power is bounded by $144$, so the omitted contribution is at most $288\varphi(10)/10<10^{-20}$.
2. To move $F$ from the lower endpoint to the root, write the joint density of the two posterior draws $u_1,u_2$ and $y$ as $\varphi(y-bu_1)\varphi(y-bu_2)/(4p(y))$ on the two unit intervals $[-1,1]$. Its logarithmic derivative in $b$ is the sum of $u_i(y-bu_i)$ for $i=1,2$, minus the posterior expectation of $U(y-bU)$. Its expected absolute value is at most $3\mathbb E|G|$. The integrand in this representation is $9(u_1-u_2)^4$, bounded by $144$. Hence $|F'(b)|\le432\mathbb E|G|<1000$. Bounded inputs justify differentiation locally. This yields the allowance in the code.
3. The program asserts the signs, both trace bounds and both fourth moment bounds. An initial double-precision estimate gave too short a bracket. Both interval signs were positive. The final upper endpoint was increased by $2\cdot10^{-16}$ and the checks rerun.

No Markov-chain simulation, statistical inference or claim about a finite-dimensional section is involved.
