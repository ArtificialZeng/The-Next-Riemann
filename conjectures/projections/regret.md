# One scalar test for the whole decision problem

This note reduces the [posterior conjecture](process.md) to a bounded integral. It also shows how the binary conjecture would settle simultaneous decisions among any **fixed finite number** of possible laws. These are reductions under the [score limit](achievability.md). A later [general proof attempt](removal.md), if correct, would imply this bound by [continuation](continuation.md). The elementary identities below make no claim to priority.

## 1. An exact identity for every observation scheme

Fix a measurement matrix. Write $f,g$ for the two projected densities, $M=(f+g)/2$ for the equal mixture, $p=g/(f+g)$ for the full posterior, and $q\in[0,1]$ for any prediction calculated from the observations. Values on a common zero set are irrelevant. For prior probability $a$ on $g$, let $C^{\ast}(a)$ denote optimal accuracy, and let $C_q(a)$ denote the accuracy under that prior of choosing $g$ when $q>1-a$. Compare using the same two conditional observation laws at every prior.

$$
\boxed{\displaystyle R=\int_0^1 [C^{\ast}(a)-C_q(a)]\thinspace da=\mathbb E_M(p-q)^2 .}
$$

Indeed, the two actions contribute $2ap$ and $2(1-a)(1-p)$ to conditional success relative to $M$. An error relative to the better action costs $2|p-(1-a)|$. For each observation the decisions differ exactly when $1-a$ lies between $p$ and $q$, apart from ties. Integrating gives the square. This formula includes singular evidence where one density vanishes. At $a=1/2$ alone, posteriors $0.6$ and $0.9$ recommend the same action, illustrating why equal-prior accuracy alone need not capture the whole experiment.

One way to attack the prediction uses the observed binary label $J$ (one for $g$) on a sample reserved for evaluation. For any measurable $|u|\le1$ depending only on the observation and instrument,

$$
R\ \ge\ \mathbb E[2u(J-q)-u^2].
$$

Condition on the observation and complete the square. Equality holds for $u=p-q$. A rule fitted on separate data with a strictly positive **limiting** expected value would disprove posterior sufficiency. A positive finite sample estimate on its own cannot do this.

## 2. A bounded integral with a sharp target

At a fixed time $t$ write $A=\rho t^d/d!$, $\sigma(x)=1/(1+e^{-x})$, and $q=\sigma(S_n(t)-A/2)$ using the score in (D). Work conditionally on the Gaussian matrix representing the observed prefix, which has the same information as its row space. For $A=0$ take $q=1/2$. Let

$$
D(f,g)=\int\frac{(f-g)^2}{f+g},\qquad
D_A=D\big(\varphi(\cdot),\varphi(\cdot-\sqrt A)\big),
$$

with $0/0=0$ and $\varphi$ the standard Gaussian density. This is triangular discrimination, between zero and two. In particular it stays finite in the exponential examples.

One has $\mathbb E_M p^2=1/4+D(f,g)/8$. Under the score limit, $(J,q)$ converges in conditional law in probability to the corresponding pair $(J,Q)$ in the Gaussian experiment, where $Q$ is its exact equal-prior posterior. Since $\mathbb E_M pq=\mathbb E Jq$ and $\mathbb E JQ=\mathbb E Q^2$, both $\mathbb E_M pq$ and $\mathbb E_M q^2$ converge to $1/4+D_A/8$. Consequently

$$
R=\frac{D(f,g)-D_A}{8}+o _ {\mathbb P}(1).
$$

The lower bound on $D$ follows automatically. **The remaining target is a single averaged upper bound at each fixed time**

$$
\boxed{\displaystyle \limsup_n\mathbb E_E D(f,g)\le D_A .}
$$

Indeed the bounded error above converges in mean, so the bound forces $R\to0$ in mean and in probability. Conversely, convergence of the posterior law gives convergence of its second moment and hence equality in the limit. The averaged quantity compares densities for the **same known** instrument before averaging over instruments.

Assuming the stated Poincaré input, the bound at every fixed $t$ therefore suffices for the entire [path conjecture](process.md). Use Step 1 there at each finite grid, replace the predicted probabilities by the true ones using $R$, then use the martingale bound in Step 3. When $\rho=0$ the same steps use the constant posterior prediction. Conversely that path law implies all the bounds by continuity of evaluation at continuous paths. At a single time the equal-prior formula tests only one threshold. [Comparing different times](continuation.md) recovers the full assertion from those equal-prior formulas.

## 3. From two possible laws to every finite decision

Fix $m$ possible laws, all with the same moments through order $d-1$ and with convergent normalized inner products of their order $d$ tensor differences from law 1. Let $v_1=0,v_2,\ldots,v_m$ realize this limiting Gram matrix in Euclidean space. Put $s=t^d/d!$. The candidate limiting experiment at time $t$ is

$$
Z\mid J=i\ \sim\ N(\sqrt{s}\thinspace v_i,I).
$$

Suppose the boxed integral bound holds for each pair at this time. Then the optimal Bayes risk converges, in probability over the instrument, to that of this Gaussian experiment **uniformly over priors and all finite action sets with losses in $[0,1]$**, for fixed $m$.

To see this, use the common reference Appell tensor in (D). With $S_1=0$, let $S_i$ use the tensor difference of law $i$ from law 1. Under label $j$ the limiting score vector has means $s\langle v_i,v_j\rangle$ and covariances $s\langle v_i,v_l\rangle$ by the joint score limit. Combinations of limiting variance zero have their centered scores tend to zero by (E)–(F). Let

$$
Q_i=\frac{\exp(S_i-s\Vert v_i\Vert ^2/2)}{\sum_l\exp(S_l-s\Vert v_l\Vert ^2/2)} .
$$

These predictions converge jointly to the uniform-prior Gaussian posterior. For a pair $i,j$, the log odds $\log(Q_j/Q_i)$ have limiting variance $s\Vert v_j-v_i\Vert ^2$ and means plus and minus half this variance under $j$ and $i$ respectively. Hence §2 applies directly to $Q_j/(Q_i+Q_j)$, including coincident limiting signals.

Write $p_i=f_i/\sum_l f_l$ under the uniform mixture $M_m$, and $M _ {ij}=(f_i+f_j)/2$. Then

```math
\begin{aligned}
\mathbb E_{M_m}|p_j-Q_j|
&\le\sum_{i\ne j}\mathbb E_{M_m}|p_jQ_i-p_iQ_j|\\
&\le \frac{2}{m}\sum_{i\ne j}\mathbb E_{M_{ij}}
\left|\frac{f_j}{f_i+f_j}-\frac{Q_j}{Q_i+Q_j}\right|
\longrightarrow0 .
\end{aligned}
```

The first inequality sums the signed determinants, the second uses $Q_i+Q_j\le1$. The convergence follows from the pairwise squared errors. For a prior vector $b$ and loss matrix $L$, the risk is the uniform-mixture expectation of

$$
p\ \mapsto\ m\min_a\sum_i b_i L _ {ia} p_i.
$$

This family is bounded by $m$ and $m$-Lipschitz in the sum norm, so weak convergence in bounded Lipschitz distance on the compact simplex proves the uniform assertion. In particular, two points with the same limiting moment tensor become statistically interchangeable at this scale. Nothing here covers a number of hypotheses growing with dimension, or the freedom to choose the measurements adaptively.

Thus a proposed universal law for distinguishing two distributions would have a concrete consequence for experimental design. The limiting geometry of *all* these finite choices would be the Euclidean geometry of a single order of moments.
