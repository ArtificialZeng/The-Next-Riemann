# 05 · When does a difference become visible?

> **Proof proposed.** The [review map](review-map.md) lists six steps to check, including where the argument uses a recent external result. The withdrawal of [06](06-instruments.md) concerns a different claim.

*Proposed mathematical conjecture, 18 December 2026. No claim of priority, independent verification or historical standing.*

Imagine two different laws of chance in a million dimensions. A coin chooses one law, and one point is drawn. You know both laws. You also know the instrument. It reports only the coordinates of the point in a random subspace. You can run any calculation you want.

**How many dimensions must you see before you can tell which world you live in?**

The proposal is that there is an entire sequence of thresholds, and a single statistical experiment at each threshold. A difference in skewness emerges at one scale. A difference in fourth moments between worlds of identical skewness emerges later. Even if the aspects they share are already easy to distinguish from Gaussian noise, those aspects may give no advantage in deciding between the two worlds.

## A formula for the best possible decision

Fix an integer $d\ge3$. For each $n$, take two specified isotropic log-concave probability laws $\mu_n,\nu_n$ on $\mathbb R^n$. Isotropic means mean zero and covariance $I_n$. A log-concave density is proportional to $\exp(-V)$ with $V$ convex, possibly infinite off a convex set. This includes uniform sampling in a convex body after centering and whitening. Coordinates may have arbitrary dependence consistent with these hypotheses.

Assume all joint moments of orders $<d$ agree exactly. Define

$$
T_n=\mathbb E _ {\nu_n}X^{\otimes d}-\mathbb E _ {\mu_n}X^{\otimes d},
\qquad \frac{\Vert T_n\Vert _ {\rm HS}^2}{n}\longrightarrow \rho\in[0,\infty).
$$

The squared norm sums over **ordered** indices, including repetitions. Equivalently $T_n$ is the difference of order $d$ cumulant tensors. Choose the laws before drawing an independent rotation-invariant random $k$-plane $E$. The observer sees $E$ and one projected sample. Use equal prior probabilities and let $P_n^{\ast}(E)$ be the supremal probability of a correct answer conditional on the instrument. In particular

$$
P_n^{\ast}(E)=\frac{1+\Vert \mu _ {n,E}-\nu _ {n,E}\Vert _ {\rm TV}}2
$$

where TV is the supremum over measurable events and subscripts denote orthogonal marginals.

> **Conjecture 05.** If $k/n^{1-1/d}\to c\in[0,\infty)$, then, in probability over $E$,
>
> $$
> \boxed{\displaystyle
> P_n^{\ast}(E)\longrightarrow
> \Phi\left(\frac12\sqrt{\frac{c^d\rho}{d!}}\right).}
> $$
>
> Here $\Phi$ is the standard normal distribution function.

This predicts the success of the best conceivable observer, with full knowledge of the two laws and no computational restriction. The possibility of exact ties in low moments and $\rho=0$ is intentional. One stringent consequence is **uniform invisibility** below the scale $n^{1-1/d}$ for any such sequence of pairs, by the fixed-order tensor bound in [the proof notes](achievability.md). Conversely $\rho>0$ gives asymptotically perfect detection above that scale. The latter implication already follows from the attainable curve below, by discarding measurements.

The prediction is for a typical known subspace. Forgetting the subspace or averaging the two projected densities before comparing them changes the experiment. Adaptive projections chosen using the laws are outside the proposal.

**A stronger prediction concerns time.** Reveal one more coordinate at a time in the same random basis. The [posterior process](process.md) should have the law of evidence from Brownian motion with a hidden drift, run at time $\rho\thinspace t^d/d!$ after $\lfloor t n^{1-1/d}\rfloor$ observations. This also predicts the probability of reaching a chosen level of confidence before a deadline. A proof draft for independent blocks against Gaussian noise is included.

## What has been established here?

[Working proof of the attainable curve](achievability.md). A particular degree $d$ polynomial decision rule asymptotically attains the displayed accuracy. The proof uses a dimension-independent Poincaré bound, with that input specified separately. It also produces a simultaneous family of Gaussian statistics for any fixed finite list of worlds sharing the lower moments.

[Optimality for independent blocks against a Gaussian](truncation.md). I obtain a matching upper bound in a proof draft for identically distributed fixed-dimensional independent blocks against a Gaussian, including exponential tails. The [two-by-two matrix integral](optimality.md) is the key step. This gives the whole proposed transition for the cube and for centered exponential coordinates. The drafts still require independent scrutiny.

**Review update.** [The general proof attempt](removal.md) now addresses optimality. The statement above is unchanged and the argument remains unreviewed. There could be more information in thin sets, nonlinear features of arbitrarily high order, or dependence between the observed coordinates. Matching the first $d$ moments of a proposed score does not rule out a completely different, stronger test. A counterexample must retain the hypotheses on the two original laws.

## Why this could matter

* **A limit theorem with an adversary.** Take one law Gaussian and $d=3$. Below $n^{2/3}$ even the best measurable test should see a typical marginal as Gaussian in TV. Centered symmetric laws move that prediction to $n^{3/4}$. The full transition would give more than a dimension threshold.
* **A hierarchy beyond Gaussian approximation.** At $d=4$ two laws can be mutually hard to distinguish even if a single observation from either is already distinguishable from a Gaussian with probability tending to one. See the [explicit example](tests.md).
* **Decision theory.** If the conjecture holds, an unrestricted classifier has no asymptotic advantage over a particular polynomial one at the first informative scale. The cost of calculating its coefficients from a description of the law is a separate problem. There is no computational hardness claim.
* **Geometry of statistical information.** At each fixed order, the only predicted distance is Euclidean distance between moment tensors, with a known factor. A [continuation argument](continuation.md) shows, under the Poincaré input, that the equal-prior formula at all times implies the entire posterior law. A [second reduction](regret.md) then gives convergence of optimal risks for any fixed finite number of worlds with a limiting Gram matrix, uniformly over priors and finite decision problems with losses in $[0,1]$.

The conjecture may fail. Its most consequential failure would be two worlds with identical tensors through order $d$ that remain distinguishable at $k\asymp n^{1-1/d}$. That would reveal a kind of information this hierarchy cannot see.

[What was searched](sources.md) · [Examples and countertests](tests.md) · [Proof of one direction](achievability.md) · [Reproduction code](verify.py)
