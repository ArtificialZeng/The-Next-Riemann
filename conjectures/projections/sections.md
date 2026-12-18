# Why typical conditional laws remain spread out

**Proof draft.** Begin with any centered isotropic log-concave law on $\mathbb R^n$. Reveal successively

$$
(u_i,T_i),\qquad T_i=u_i^\top X+\sigma_i\xi_i,
$$

with fresh independent $u_i\sim N(0,I_n/n)$ and independent standard normal $\xi_i$. The deterministic noise schedule may be arbitrary within $n^{-4}\le\sigma_i\le1$. Let $m_i,C_i$ be the posterior mean and covariance given the first $i$ readings and their rows under this one specified law. For fixed $d\ge3$, $M=O(n^{1-1/d})$ and every fixed $D>0$, the following simultaneous event has probability $1-O(n^{-D})$,

$$
\max _ {i\le M}\Vert C_i\Vert _ {\rm op}\le2,\qquad
\min _ {i\le M}\mathrm{tr}C_i\ge n/2 .\tag{1}
$$

The constants are uniform over deterministic schedules. This is a probability statement for a random sequence, with no claim about adversarially selected readings or all schedules simultaneously.

The conditional density is log-concave because the original density is multiplied by Gaussian factors along the observed directions. For such a law the Poincaré constant is at most a universal constant times the covariance operator norm by [Bizeul, Klartag and Lehec, Theorem 1.1 and (3)](https://arxiv.org/pdf/2610.05474#page=2). This input applies at every good past, including an arbitrarily small positive observation noise. We stop just after the first failure of (1). Write $\mathbb E _ -$ for expectation given the past before both the next row and its reading.

## 1. An upper bound on covariance

On a good past, center the conditional input at its mean and use [the one-row estimate](one-row.md), with $\gamma=1/(8d)$ and arbitrary failure exponent $F$ to be chosen larger than $D+20$. Set $C=C _ {i-1}$, $u=u_i$, $h=Cu$, $v=u^\top C u+\sigma_i^2$ and $\delta=n^{-1/2+\gamma}$. With conditional probability at least $1-O(n^{-F})$,

$$
\Delta_i=C_i-C _ {i-1}=-hh^\top/v+R_i,\qquad
\Vert R_i\Vert _ {\rm op}\le C_0\delta,\qquad
\Vert m_i-m _ {i-1}\Vert \le C_0\sqrt{\log n},\qquad v\ge1/4 .\tag{2}
$$

Use deterministic constants from the one-row result and include the row norm bound in this good-step event $G_i$. The identity $\mathbb E _ -\Delta_i=-\mathbb E _ -[(m_i-m _ {i-1})(m_i-m _ {i-1})^\top]\preceq0$ follows from conditional variance. On the exceptional event, the $L^2$ norm of $\Vert \Delta_i\Vert _ {\rm op}$ before restriction is $O(n)$ by conditional Jensen, since $\mathrm{tr} C_i\le\mathbb E[\Vert X-m _ {i-1}\Vert ^2\mid\text{new past}]$ and the centered fourth norm moment is $O(n^2)$ on a good past. The latter follows from Poincaré or fixed coordinate fourth moments. The $L^2$ norm of the mean increment is at most $\sqrt{2n}$ by the same argument.

Put $B_i=\Delta_i\mathbf1 _ {G_i}$ until the stopping time, zero afterwards, and let $Z_i=B_i-\mathbb E _ -B_i$. The following inequalities hold on all pasts, with zero increments after stopping.

```math
\begin{aligned}
\mathbb E_- B_i&\preceq O(n^{1-F/2}) I,\\
\|\mathbb E_-B_i\|_{\rm op}&=O(\delta+n^{-1}),\\
\lambda_{\max}(Z_i)&\le C_1\delta,\qquad
\mathbb E_- Z_i^2\preceq C_1(\delta^2+n^{-1})I.
\end{aligned}\tag{3}
```

The first follows by Cauchy–Schwarz on discarded steps and the nonpositive drift. For the others use $0\preceq hh^\top/v\preceq 2I$ and, on good steps, $hh^\top/v\preceq4hh^\top$. The unconditional row second moment on the given past is $\mathbb E _ - hh^\top=C^2/n$. Thus the conditional mean norm of the rank-one **matrix after averaging** is $O(1/n)$, and its averaged square is bounded by twice the same matrix average. Apply $(U+V)^2\preceq2U^2+2V^2$ and $\mathbb E _ -Z_i^2=\mathbb E _ -B_i^2-(\mathbb E _ -B_i)^2$. Only the upper eigenvalue needs to be small in (3).

By [Tropp's one-sided matrix Freedman inequality, Theorem 1.2](https://arxiv.org/pdf/1101.3039#page=2), the probability of $\lambda _ {\max}(\sum _ {i\le j} Z_i)>1/2$ for any $j\le M$ is at most

$$
n\exp\lbrace -c_1/(M(\delta^2+n^{-1})+\delta)\rbrace .
$$

This is smaller than any fixed inverse power because $2\gamma<1/d$. The accumulated positive drift is $o(1)$ by (3). Apart from this event and probability $O(M n^{-F})$ of bad steps up to stopping, the upper bound in (1) cannot fail first.

## 2. A lower bound on trace

The scalar conditional expectations $Q_i=\mathbb E[\Vert X\Vert ^2\mid\text{past through }i]$ satisfy

$$
\mathbb E|Q_i-n|^p\le \mathbb E|\Vert X\Vert ^2-n|^p=O_p(n^{p/2})
$$

for every fixed even $p$. Use the dimension-free Poincaré input for the initial law to bound centered moments of $\Vert X\Vert$ as in the one-row note, and factor the difference of squares. Taking $p$ large and a union bound proves $Q_i\ge3n/4$ for every $i\le M$ except with probability $O(n^{-D-1})$.

The mean increments are vector martingale differences. Truncate each to $G_i$ before stopping as above, put zero afterwards and subtract its conditional mean. The discarded drift per step is $O(\sqrt n\thinspace n^{-F/2})$ by Cauchy–Schwarz. Each centered truncated vector $z_i$ has norm at most $C_2\sqrt{\log n}$. Apply the same Freedman theorem to

```math
\begin{pmatrix} 0&z_i^\top\\z_i&0\end{pmatrix}.
```

Its largest eigenvalue is the norm of $z_i$, and the conditional square is bounded by $C_2^2\log n$ times identity. With threshold $\sqrt n/3$ the failure probability is at most

$$
(n+1)\exp\lbrace -c_2 n/(M\log n+\sqrt{n\log n})\rbrace .
$$

Thus all means up to stopping, including a possible crossing step, have norm below $\sqrt n/2$ outside the stated exceptions. Since $\mathrm{tr} C_i=Q_i-\Vert m_i\Vert ^2$, the lower bound cannot fail first either. This proves (1).

This use of the posterior is within a single input law. In comparing two laws one cannot assume the same past is typical under both. The [noise comparison](removal.md) weighs histories by the geometric mean of their two densities, so Cauchy–Schwarz controls the exceptional histories separately.
