# How a missed clue must improve a later decision

**Reduction, proof draft.** Assume the dimension-free Poincaré input used in [the score argument](achievability.md). For one fixed sequence of pairs satisfying [05](05-decision.md), suppose the **average** optimal equal-prior accuracy at some fixed time $u>0$ has limsup at most the predicted value. Then at **every earlier fixed time** $0<t<u$, the full posterior is approximated in mixture mean square by the predicted logistic score. Thus the scalar conjecture at all times is equivalent to the [posterior path law](process.md). In fact it suffices to prove the averaged upper bound along any unbounded set of fixed times.

This is a statement about the same single sample throughout. The next coordinates have to be drawn in the prescribed order. The argument does not assume independence of projected coordinates under the input law.

## 1. New measurements can supply an independent increment

Use the Gaussian row representation of the nested instrument. Write $H=\pm1$ for the chosen law, $A(v)=\rho v^d/d!$, $a=A(t)$, $b=A(u)-A(t)$ and $L_v=S_n(v)-A(v)/2$. Assume $\rho>0$. Let $\mathcal F$ contain the label, the entire latent vector $X$ and the Gaussian rows through time $t$. Conditional on $\mathcal F$, draw two independent continuations of the Gaussian rows from $t$ to $u$. Write $D_i=L_u^{(i)}-L_t$ for $i=1,2$.

**Claim.** Conditional on either label, $(D_1,D_2)$ converges to two independent copies of $N(Hb/2,b)$. In particular given $\mathcal F$, the conditional law of the increment converges weakly in probability to this fixed label-dependent Gaussian.

Here are details for the independence claim. Apply (E) and (F) in the score argument to each of the three row sets, using the same scalar weights and the same auxiliary Gaussian vectors wherever a row is shared. There is only one sample, so the removed span is the line through $X$. The three replacement errors vanish together by a union bound. Their deterministic shifts are $\mathbf1 _ {\lbrace H=+1\rbrace }$ times $a,a+b,a+b$, up to terms tending to zero. Conditional on the weights, the normalized Gaussian vectors in (F) have correlations

$$
\sqrt{Q_t/Q _ {u,1}},\quad \sqrt{Q_t/Q _ {u,2}},\quad
Q_t/\sqrt{Q _ {u,1}Q _ {u,2}},
$$

respectively for the prefix with each continuation, then between the two continuations. Here $Q$ sums the squared scalar weights in the indicated row set. The three limits are $\sqrt{t/u},\sqrt{t/u},t/u$. The fixed-chaos contraction argument of [Step 1](process.md) raises correlations to power $d$. Restoring the amplitudes gives the centered Gaussian covariance

```math
\begin{pmatrix}
a & a & a\\
a & a+b & a\\
a & a & a+b
\end{pmatrix}.
```

In particular the last off-diagonal term is $(a+b)(t/u)^d=a$. Taking the two differences and subtracting $b/2$ gives the claimed independent limits.

For a bounded continuous real test function $h$, conditional independence of the **original** two continuations gives

$$
\mathbb E[(\mathbb E[h(D_1)\mid\mathcal F])^2\mid H]
=\mathbb E[h(D_1)h(D_2)\mid H].
$$

The mean and second moment just established give mean-square convergence to the Gaussian integral. Thus the limiting increment, given the label, is independent of *any* jointly converging, bounded, early statistics, even ones varying with $n$. The conditioning here averages over future orientations. This is sufficient because the final upper bound concerns average performance. No conditional independence for a fixed full instrument is required.

## 2. A strictly convex value of future information

Let $p_n$ be the true probability of the second label given the early rows and their readings, and $q_n=\sigma(L_t)$ with $\sigma$ the logistic function. Take any subsequential joint limit $(H,P,Q)$ of $(H,p_n,q_n)$ under the equal mixture. It exists along a further subsequence by compactness. Write $J=(H+1)/2$. By the posterior identity tested against continuous functions of $(p_n,q_n)$, and by the label-conditional score limit,

$$
\mathbb E[J\mid P,Q]=P,\qquad
\mathbb E[J\mid Q]=Q,\qquad
\mathbb E[P\mid Q]=Q.
$$

The second identity follows because the two limiting normal laws for $L_t$ have log likelihood ratio exactly $L_t$.

Consider the legal final rule choosing the second law when $p_n e^{D_1}>1-p_n$. Suppose an observer knows the two distributions and can compute $p_n$ exactly. The rule uses only the rows and observations available at time $u$. By §1 the limiting success is $\mathbb E F_b(P)$, where

$$
F_b(x)=\int _ {\mathbb R}\max\lbrace x f _ +(y),(1-x)f _ -(y)\rbrace \thinspace dy,\qquad
f _ \pm=\text{density of }N(\pm b/2,b).
$$

Indeed the limiting decision boundary has probability zero since $b>0$, including when $P$ takes values zero or one. The log likelihood ratio of this increment is $y$. The function $F_b$ is strictly convex on $[0,1]$. For any two distinct priors the preferred actions differ throughout a nonempty open interval of likelihood ratios, which has positive probability since $f _ +/f _ -=e^y$ has full positive range. The pointwise convexity inequality for the maximum is strict there.

Conditional Jensen now gives

$$
\mathbb E F_b(P)\ \ge\ \mathbb E F_b(Q)
=\Phi\big(\sqrt{a+b}/2\big).
$$

The equality on the right uses two conditionally independent Gaussian log likelihood increments of times $a,b$. The inequality is strict unless $P=Q$ almost surely. The optimal final accuracy dominates this rule **on average**. For each Gaussian row matrix the rule can be implemented from its orthogonal projection, and the optimal accuracy depends only on the row space. Thus the assumed upper bound forces $P=Q$ in every subsequential limit, proving $\mathbb E(p_n-q_n)^2\to0$.

For $\rho=0$, optimal success at $u$ tending to $1/2$ forces the same at earlier times by discarding readings. Use $\mathbb E|p_n-1/2|=\mathbb E P^{\ast} _ n(t)-1/2$ and the constant prediction $q_n=1/2$.

## 3. Consequences and limits

Taking $u$ beyond each finite grid, [Steps 1 and 3](process.md) now give the posterior path law. Conversely that law gives the fixed-time optimal success by integrating the continuous function $\max(x,1-x)$. If an observation count has normalized limit $c$ but differs from the floor at $c$, sandwich it between fixed earlier and later times using nested projections and continuity of the target curve. At $c=0$ use the trivial lower bound. This proves the claimed equivalence.

Together with the [finite-decision reduction](regret.md), equal-prior optimality for all pairs and times would imply the limiting risks of **every** bounded finite decision among a fixed number of hypotheses. A useful contrapositive is that detecting positive limiting mean-square posterior error at one time forces excess equal-prior success at any strictly later fixed time along a subsequence. An isolated equal-prior check at the original time could miss it. This argument still needs an upper bound at later finite times. The uninformative bound of one reached in the infinite-time limit cannot substitute for it.
