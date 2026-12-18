# 07 · How many points reveal a hidden section?

[Two quantitative predictions](cube.md) · [Fixed clouds on products](blocks.md) · [Boundary proofs](boundary.md) · [Entropy argument](entropy.md) · [中文综述](README.md)

**Proposed conjecture, 18 December 2026.** The open part of this proposal concerns arbitrary sequences of isotropic log-concave laws. The [two boundary arguments](boundary.md) are proof drafts. Priority, general validity and historical significance remain undetermined.

Take an isotropic convex body in a very high dimensional space. Pass a random affine plane through a uniformly sampled point, then scatter independent uniform points on the resulting section. Hide the plane. Could essentially the same cloud come from repeated reconstructions of *one noisy photograph of the entire body*?

The question has a proposed sharp answer. At vanishing mean square displacement per coordinate and per point, every sublinear cloud should admit both explanations. A linear number of points can retain the geometry of the plane. The conjecture concerns this particular transport cost. A test sensitive to tiny perturbations may see a difference much earlier.

## One law and two ways of drawing a cloud

Let $\mu_n$ be **any** full-dimensional log-concave probability density on $\mathbb R^n$ with mean zero and covariance $I_n$. Dependence between all coordinates is allowed. Take $1\le k<n$, $r_n=k/n\to\alpha\in(0,1)$, and fix $0\le t<\infty$. The case $t=0$ is the geometric question above. Independently sample $X\sim\mu_n$, $G\sim N(0,I_n)$ and a Haar $k$-frame $A$ with orthonormal rows.

* **Section.** Given $A$, $AX$, and $Y_t=\sqrt t X+G$, take $l=l_n$ independent samples from the conditional law of $X$. For $t=0$ ignore $Y_0$. For the uniform law of a convex body we use uniform probability in the section, with the section selected by a typical point of the body.
* **Denoising.** With a fresh experiment of the same prior, given only $Y _ \gamma=\sqrt\gamma X+G$, take $l$ independent samples from the conditional law of $X$.

All samples within one cloud share **one** observation. Average over the instrument, point and noise to obtain the two laws of the ordered clouds alone, $\Pi^S _ {n,l}(t)$ and $\Pi^G _ {n,l}(\gamma)$ on $(\mathbb R^n)^l$. A point in either cloud has marginal law $\mu_n$. The joint law carries all the information in question. Coupling two laws after discarding the data can cost much less than coupling two posteriors at fixed data.

Use the full-dimensional Gaussian denoising curve of this particular body,

$$
m_n(u)=\frac1n\mathbb E\big\Vert X-\mathbb E[X\mid Y_u]\big\Vert ^2,\qquad
\gamma_n=\inf\lbrace u>t:(u-t)m_n(u)\ge r_n\rbrace .
$$

This prescription uses no random sections. It gives $(\gamma_n-t)m_n(\gamma_n)=r_n$ exactly. The first crossing convention removes any need for an assumption about uniqueness. See the justification below.

## The conjecture

For each such choice of $k_n,t$ and integers $l_n\ge2$,

$$
\boxed{\quad
\left[\ \text{for every sequence }\mu_n,\quad
  \frac{W_2^2\left(\Pi^S _ {n,l}(t),\Pi^G _ {n,l}(\gamma_n)\right)}{n l}
       \longrightarrow 0\ \right]
\quad\Longleftrightarrow\quad l_n=o(n).\quad}
$$

Here $W_2^2$ is the infimum, over all joint realizations of the two clouds with the stated marginal laws, of $\mathbb E\sum _ {i=1}^l\Vert X_i-X' _ i\Vert ^2$. A proof would give one coupling controlling an entire random configuration, even as its size grows with dimension. The direction from left to right already follows from [the Gaussian calculation](boundary.md). The proposed universal direction is from right to left.

At $t=0$ the equation $\gamma_n m_n(\gamma_n)=k/n$ is the heart of the prediction. For a Gaussian prior this reduces to $\gamma_n=r_n/(1-r_n)$. For a general prior the curve changes, since the rest of the body can help predict the missing coordinates. That dependence was decisive in the [failure of 06](separation.md). This new conjecture also changes the observable, averaging convention and aspect ratio. It makes no prediction about the risk for an arbitrary discrete decision in 06.

## Three ways the conjecture could change the subject

1. **Typical sections from a heat flow.** For two points it predicts

   ```math
   \frac{1}{n}\mathbb E\mathrm{tr}\mathrm{Cov}(X\mid A,AX,Y_t)
      =m_n(\gamma_n)+o(1).
   ```

   Indeed each side is half the expected normalized squared distance of the corresponding two samples. Cauchy–Schwarz transfers the squared distance because every point has second moment $n$. With $t=0$ this would recover the mean squared radius about the centroid of a random section by Gaussian smoothing of the original law alone.
2. **Every macroscopic direction at once.** The difference of the two *expected posterior covariance matrices* should have trace norm $o(n)$. Apply the two-point argument to a symmetric contraction $B_n$ in the quadratic form of the difference vector. The error is bounded independently of $B_n$, so we may take the sign matrix of the deterministic covariance difference. This would control all deterministic blocks, including blocks chosen using the prior. A single trace identity does not imply this conclusion.
3. **The distribution of the reconstruction itself.** Taking $l\to\infty$ with $l=o(n)$ gives $W_2^2/n\to0$ between the two laws of the posterior means. In either experiment the cloud average estimates its posterior mean with expected squared cost at most $n/l$. Jensen's inequality controls transport between cloud averages. More generally every cloud statistic that is 1-Lipschitz in the distance $\Vert x-x'\Vert _ {\rm F}/\sqrt{nl}$ has asymptotically equal expectations. Such tests can combine coordinates, points and known features of the prior.

## Why the calibration is well-defined

For fixed $n$, write $Y_u=\sqrt u X+G$. Then $u m_n(u)=\mathbb E\Vert G-\mathbb E[G\mid Y_u]\Vert ^2/n$. As $u\to\infty$ the joint density of $(Y_u/\sqrt u,G)$ tends in $L^1$ to that of independent $(X,G)$, by continuity of translations of the density of $X$ in $L^1$ and dominated convergence. For a bounded, centered truncation of $G$ its conditional mean therefore tends to zero in $L^1$, hence in $L^2$ by boundedness. Conditional Jensen controls the discarded tail. This proves $u m_n(u)\to1$. The argument is at fixed dimension only.

For finite $u$ the joint law of $(X,Y_u)$ varies continuously in total variation by translations of the Gaussian density. For a bounded truncation of $X$ the optimal estimation error is continuous, since the estimates can be restricted to the same ball and the losses are uniformly bounded. Truncation changes the square root of the risk by at most the $L^2$ norm of the tail, uniformly in $u$, by the distance-to-subspace characterization of conditional expectation. Hence $m_n(u)$ is continuous. At $u=t$ the product vanishes, and at infinity it tends to one. This proves the first crossing assertion.

## What would refute it?

A single fixed $\alpha,t$ and a sequence of convex bodies suffice. Even $l=2$ would suffice if the predicted trace or the covariance of a deterministic block were wrong by order $n$. Another possible failure has correct overlaps and incorrect nonlinear statistics. For instance, for a 1-Lipschitz scalar function $f$ the statistic

$$
\frac{1}{n}\sum _ {j=1}^n f\big((X _ {1j}-X _ {2j})/2\big)
$$

is 1-Lipschitz in the normalized two-point distance. A persistent difference in this expectation would refute the conjecture directly. A discrepancy confined to a vanishing fraction of the total squared displacement needs additional amplification.

The [boundary proof](boundary.md) verifies the positive direction for rotationally invariant laws. A different [conditional transport argument](entropy.md) gives both directions for every sequence with sublinear relative entropy to the standard Gaussian. A [third argument](blocks.md) addresses the [cube test](cube.md) and products of finitely many fixed compact block types for a fixed number of points. It leaves growing clouds on the cube open. The [literature and test plan](context.md) separates known results, the calibration heuristic and the unresolved issue. No estimate of time to solution or claim of external review is made.
