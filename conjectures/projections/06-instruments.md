# 06 · Can noise replace missing dimensions?

> **Withdrawn.** The [counterexample draft](../hidden-sections/separation.md) gives limiting accuracies of one and one half for the same decision. See also [the symmetric example](../hidden-sections/symmetric.md). The original proposal follows for comparison.

**Proposed conjecture.** A question about what an observer can learn from one draw, with no choice of a distinguished moment, exponent, basis or classifier. The object is the entire decision problem for a fixed list of laws. No priority or historical standing is asserted.

## Two instruments

Choose a fixed finite number $m\ge2$ of known centered isotropic log-concave laws on $\mathbb R^n$. They may change with $n$ and must be specified before any measurement directions are drawn. The observer knows the list. An unknown label $i$ selects one law, which produces **one** draw $X$. Take $1\le k\le n$, $r=k/n$.

* **Instrument P.** Report $AX$ exactly, with $A$ a known independent Haar frame of $k$ orthonormal rows.
* **Instrument N.** Report $\sqrt r\thinspace X+\sqrt{1-r}\thinspace G$ in all $n$ coordinates, with an unobserved independent standard Gaussian $G$.

For any prior $b$ on the labels and any loss matrix $\ell$ with $m$ rows, finitely many columns and entries in $[0,1]$, let $R_P(A;b,\ell)$ and $R_N(b,\ell)$ be the smallest possible expected losses. The observer may use any measurable rule. For P the risk is conditional on the known frame.

> **Projection–noise conjecture.** For every such sequence with $k/n\to0$,
>
> $$
> \boxed{\ \sup _ {b,\ell}\left|R_P(A;b,\ell)-R_N(b,\ell)\right|
> \ \xrightarrow{\ \mathbb P_A\ }\ 0.\ }
> $$
>
> Even the two-label, equal-prior, correct-or-incorrect prediction for all sublinear $k$ is open in this draft.

Thus knowing a vanishing fraction of the coordinates in a random basis with infinite precision could be decision-theoretically equivalent to seeing every coordinate through calibrated Gaussian noise. The formula is about choosing between candidate **laws**. Estimating the whole hidden draw, letting the number of alternatives grow, choosing the measured subspace, or learning the laws from training data would change the question.

The calibration has an elementary reason. Under the standard Gaussian reference, the conditional mean of the latent vector given P is $A^\top AX$, with covariance $A^\top A$, whose frame average is $rI$. Given N it is $\sqrt r$ times the reported vector, with covariance $rI$. Equal average reconstruction accuracy for this one law is easy. The conjecture asks whether the same calibration also preserves every bounded finite decision about which of several possibly non-Gaussian laws generated the data.

## Why this could fail

* A random projection can retain exact angular data that adding noise destroys. Discrete independent signs against a Gaussian are perfectly separated by one known scalar projection. Under N at $r=1/n$ their likelihood is asymptotically indistinguishable from Gaussian. Indeed for a scalar sign the squared likelihood integral relative to the standard Gaussian is

$$
\frac{\exp(r/(1+r))+\exp(-r/(1-r))}{2\sqrt{1-r^2}}
=1+O(r^4)
$$

by a Gaussian integral. The product integral tends to one. This violation drops log-concavity.
* The sublinear restriction is essential even for a uniform ball against a Gaussian. [The radial calculation](scope.md) gives distinct limiting accuracies at every fixed $0<r<1$.
* Equality for each fixed pair of labels at a single equally weighted decision does not imply equality for multiple hypotheses or asymmetric losses. Proving the supremum requires control of the full posterior vector.
* A counterexample inside the hypotheses needs only two laws, one sequence $k=o(n)$ and a decision with a nonvanishing risk gap on a set of frames of nonvanishing probability. The hardest range may be $k=n^{1-o(1)}$ with $k/n\to0$.

## What is known in these notes

1. In the fixed-order regimes of [05](05-decision.md) the notes give an unreviewed proof route for P. The direct Gaussian calculation in [the scope note](scope.md) gives the same risk curve for N. For fixed lists one must also check the common geometry of the score vector.
2. The [oscillating example](oscillation.md) gives a separate test beyond **every** fixed-order regime. Each fixed cumulant gap tends to zero even in ambient Hilbert–Schmidt norm. Yet the proposed proof gives the same nontrivial accuracy on both instruments, with an adjustable value throughout $(1/2,1)$. It also gives the same finite family of limiting likelihoods for product densities with parameter $t\in[-1,1]$. The finite-decision argument of [the risk note](regret.md) applies by uniform integrability of the reference likelihoods. The mechanism here uses a growing oscillation frequency.
3. The oscillating example distinguishes two superficially similar calibrations. Take $r\sim(\log n)^{-1/2}$ and $v=1$ there. Giving the observer $\sqrt r X+G$ instead of N reduces the normalized signal fraction to $r'=r/(1+r)$. The scalar squared signal changes by the limiting factor $\exp(q(r'-r))\to e^{-1}$. Repeating §2 of the example gives accuracy $\Phi(e^{-1/2})\approx0.7279$ compared with $\Phi(1)\approx0.8413$. Even a relative perturbation of the signal fraction tending to zero can matter.

The proposed identity would turn a question about exact random sections into one about a Gaussian smoothing semigroup, including regimes where no fixed collection of cumulants describes the answer. Conversely a failure could expose information preserved by dimension reduction that cannot be reproduced by this noise model. Both outcomes lead to a specific research program. The next test is to break the sign symmetry of the oscillation example, for instance with positive and negative even perturbations adjusted to preserve variance, or to use interacting high-dimensional convex bodies whose dependence does not factor.
