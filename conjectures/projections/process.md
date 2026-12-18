# What if the observer can keep looking?

**A stronger proposed law.** Fix the pair in [05](05-decision.md). Choose one Haar orthonormal basis, independently of the draw. The observer knows the basis from the beginning. Reveal, in order, the first $\lfloor t n^{1-1/d}\rfloor$ coordinates of that **same** draw. Write $\pi_n(t)$ for the posterior probability of the second law, with equal priors. It always exists under the mixture, including at points where only one law has density. Future directions are chosen in advance. The observer may decide when to stop but may not steer the instrument.

Let $H\in\lbrace -1,+1\rbrace$ be the hidden fair label, with $+1$ the second law. Let $W$ be standard Brownian motion independent of $H$. Define

$$
A(t)=\rho\thinspace t^d/d!,\qquad
\pi(t)=\frac{1}{1+\exp[-W(A(t))-H A(t)/2]} .
$$

> For every fixed finite $T$, the conditional law of $(H,\pi_n)$ given the basis converges, in probability over the basis, to the law of $(H,\pi)$ on $[0,T]$, with the usual Skorokhod topology on right-continuous paths with left limits.

At $t=c$ the decision threshold $1/2$ gives the prediction in 05. The process asserts much more. Twice as many measurements deliver $2^d$ times the Brownian time. For a confidence target $b\in(1/2,1)$ and $\rho>0$, the chance of reaching that confidence on either side before $T$ tends to

$$
\Pr\left(\sup _ {0\le s\le A(T)}|W(s)+s/2|\ge\log(b/(1-b))\right).
$$

This follows by reflection of the hidden label, continuity of the paths and absence of atoms of the Brownian maximum with drift at positive levels. The assertion concerns the distribution of this rule. Ordinary path convergence alone does not transfer every possible adaptive optimization problem involving additional observed data.

## Proof draft in the independent-block case against Gaussian noise

The proof below applies in the setting of [the truncated estimate](truncation.md) for every fixed $d$ with $\rho>0$. It illustrates why a two-point decision rule is only one observable of the underlying proposal.

### Step 1. A single nested instrument and the polynomial scores

Take one matrix of independent Gaussian rows up to horizon $T$. Gram–Schmidt in the given order yields a Haar frame. On knowing the matrix, each prefix observation is equivalent by an invertible transformation to the corresponding orthonormal prefix. The conditional law of the posterior path depends only on the flag of subspaces. An independent completion of the frame conveys no information.

Compute the statistic $S_n(t)$ of [the attainable curve](achievability.md) for each positive time with the corresponding prefix. For any fixed finite list of times, the joint conditional limits of these scores, in probability over the instrument, are

$$
S_n(t)\ \Rightarrow\ W(A(t))+\mathbf1 _ {\lbrace H=+1\rbrace }A(t).
$$

Here are the changes needed to the one-time proof. Its negligible terms remain negligible simultaneously by the union bound. In (F) the normalized Gaussian vectors for two prefixes $s\le t$ of the same sample have conditional scalar correlation $\sqrt{Q(s)/Q(t)}\to\sqrt{s/t}$. Across independent replicas all conditional scalar correlations tend to zero, by asymptotic orthogonality of the samples and the conditional law of large numbers on the common prefix. The normalized Wick polynomials therefore have limiting covariance $(s/t)^{d/2}$ within a replica, zero between replicas. The amplitude $\sqrt{A(s)A(t)}$ changes this to $A(s)$ within a replica.

For joint Gaussianity, put the finitely many conditional Gaussian vectors on one isonormal Gaussian space. Their kernels are the normalized tensor $T_n$ with each slot embedded isometrically in the appropriate copy. The $j$-contraction between copies equals the embedded self-contraction multiplied by the scalar correlation to power $j$, so every intermediate contraction tends to zero, uniformly over the correlations. Apply the same fixed-chaos theorem to each linear combination of kernels, taking subsequences on which the scalar correlations converge. Combinations with zero limiting variance vanish in mean square. The two-replica second-moment argument then gives the stated conditional convergence. Time zero has score zero.

### Step 2. Replace the scores by the actual posterior

For each fixed $t>0$, the squared error estimate in §5 of [the matrix argument](optimality.md) and removal of $o(1)$ mass imply

$$
\lim _ {M\to\infty}\limsup_n\mathbb E_0\left|L_t-\min(M,e^{S_n(t)-A(t)/2})\right|=0.
$$

For $l,y\ge0$, $(1+l)|l/(1+l)-y/(1+y)|\le |l-y|$. Multiply by the mixture density $(1+L_t)/2$ relative to the Gaussian experiment. Removing the clipping **after** taking the sigmoid costs at most $1/(1+M)$. Thus the true posterior differs in mixture $L^1$ by $o(1)$ from the sigmoid of $S_n(t)-A(t)/2$. This also holds in probability conditionally over the matrix. A union bound over the fixed times gives the required finite-dimensional distributions jointly with the label. No uniform second moment for the original likelihood was assumed.

### Step 3. Control what happens between observations

Conditional on a fixed instrument, the posterior under the equal mixture is a bounded martingale in the observed prefixes. On any deterministic grid with spacing $\Delta$ (the last interval can be shorter), Doob's fourth-moment inequality and a union bound give

$$
\Pr\big(\max_i\sup _ {t_i\le t\le t _ {i+1}}|\pi_n(t)-\pi_n(t_i)|>\eta\mid E _ \bullet\big)
\le \frac{(4/3)^4}{\eta^4}
\sum_i\mathbb E\big[|\pi_n(t _ {i+1})-\pi_n(t_i)|^4\mid E _ \bullet\big].
$$

For fixed grid the right side converges in probability to the same sum of limiting moments, since the variables are bounded. The sigmoid is $1/4$-Lipschitz, $A$ has bounded derivative on $[0,T]$, and the fourth moment of each Brownian increment is three times its variance squared. Thus the limiting sum is $O_T(\Delta)$ for fixed $\eta$. Approximating both paths by grid interpolation proves convergence against bounded Lipschitz tests in probability over the instrument. More explicitly the conditional distance to the interpolated law is bounded by $2\eta$ plus twice the probability above. At fixed grid the interpolated laws converge in bounded Lipschitz distance by finite-dimensional convergence. The limiting path is continuous. Send the mesh to zero, then $\eta$ to zero. This proves the path assertion in the specified class.

## The additional step for the general law

[One bounded integral](regret.md) gives an equivalent upper-bound target under the score limit, and a consequence for decision problems among any fixed finite number of alternatives.

The [two-continuation argument](continuation.md) shows that the seemingly stronger path prediction follows from the equal-prior formula across times under the same Poincaré input. A posterior error at one time could leave the decision at that time unchanged, yet would improve a later decision.

Step 1 uses only the stated tensor and Poincaré bounds, and Step 3 uses only the martingale property and the candidate limit. The [general proof attempt](removal.md) combined with [continuation](continuation.md) aims to show that the full posterior given the projected vector is well approximated by the polynomial score. This gives a sharp target for a disproof. Find a feature of the projected observation which still helps predict the label after the proposed score is known. Such residual information would be a failure of the stronger law. To disprove the fixed equal-prior formula one must show strictly better asymptotic equal-prior success.
