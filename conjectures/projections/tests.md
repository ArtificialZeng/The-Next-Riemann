# Experiments designed to break the prediction

All numbers in the first table are limits at $k/n^{1-1/d}\to c$. Equal priors, one sample and a known randomly oriented instrument are essential. Each row uses independent copies of its stated scalar input.

| First law and second law | $d$ | $\rho$ | $c=1$ | $c=2$ | Status in this draft |
|---|---:|---:|---:|---:|---|
| Standard Gaussian and $\mathrm{Exp}(1)-1$ | 3 | $4$ | 65.85% | 87.59% | Both bounds in the [block argument](truncation.md) |
| Standard Gaussian and uniform $[-\sqrt3,\sqrt3]$ | 4 | $36/25$ | 54.87% | 68.79% | Both bounds by [two](optimality.md) [arguments](truncation.md) |
| The common-skewness pair below | 4 | $(75/64)^2$ | 54.76% | 68.38% | [Matching bounds in the new block proof draft](interpolation.md) |

## Two worlds that are each easy to distinguish from Gaussian noise

Let $U$ be a centered unit-rate exponential, $G$ standard Gaussian and $V$ a centered Laplace variable with variance one. Take independent variables and set

$$
X=\sqrt{3/8}\thinspace U+\sqrt{5/8}\thinspace G,\qquad
Y=\sqrt{3/8}\thinspace U+\sqrt{5/8}\thinspace V.
$$

Both marginal laws are log-concave by preservation under convolution. Their means and variances are zero and one. Their common third cumulant is $2(3/8)^{3/2}$. The fourth cumulants are $6(3/8)^2$ and $6(3/8)^2+3(5/8)^2$, respectively. The difference is $75/64$. Writing these sums does not give the observer $U$.

At $k\asymp n^{3/4}$ the [achievability theorem](achievability.md) at order three already separates **either** world from a Gaussian with probability tending to one. The proposed exact accuracy for separating them from each other at $c=1$ is only $0.54760157\ldots$. An observer who learns the shared component of the individual sample using the large cubic signal might be able to do better. Demonstrating a strictly better limiting test in this example would refute 05. Detecting the common skewness alone cannot select a law.

## Deliberately breaking the assumptions

* Remove log-concavity and the claimed upper bound may fail in **one dimension**. For independent fair signs against a Gaussian, the law conditional on the projection is finitely supported. A continuous Gaussian assigns zero mass to that finite set. The first three moments agree and a known projection separates the laws perfectly. Even adding independent Gaussian noise of standard deviation $2^{-3n}$ and rescaling to unit variance does not repair this. Use intervals of radius $2^{-2n}$ around the at most $2^n$ projected centers. Their total Gaussian measure vanishes while the noisy discrete law assigns the union probability tending to one. The smoothed input is not log-concave.
* Remove random orientation. A single coordinate of the cube is visibly non-Gaussian at every $n$. Conversely a statistician who cannot see the instrument may only observe a rotational mixture. Neither experiment is the known Haar projection in 05.
* Remove the scale condition on $\rho$. A fixed-dimensional non-Gaussian component, padded with Gaussian coordinates, need not become visible at the same scale as $n$ copies. The proposed formula gives $1/2$ at finite $c$ when $\rho=0$. It does not predict the next threshold in that case.
* A radial law is a stress test for the use of ordered tensor entries. For the uniform Euclidean ball scaled to isotropy, $\mathbb E X_i X_j X_k X_l$ equals $(n+2)/(n+4)$ times the Gaussian fourth moment by rotation invariance and the radial fourth moment. The squared tensor difference is $12n(n+2)/(n+4)^2$, so $\rho=0$ and no nontrivial fourth-order curve is predicted. This distinguishes the ball from the cube.

## Recorded finite checks

The exact arithmetic tests include direct integration of the [prior-dependent regret](regret.md) for two five-cell laws with singular cells. The integrated regret and the squared posterior error both equal $1081/5400$. The [continuation](continuation.md) covariance calculation is checked symbolically at orders three through nine. These calculations test constants and matrix algebra only.

Run `python3 verify.py` from this directory with Python 3, NumPy and SymPy. Exact versions and seeds appear in [the output](checks.txt). No samples train the decision rule. The experiments use the fixed statistic (D) with its finite mean separation divided by two as threshold. They do not compute an optimal likelihood.

| Pair | $n$ | $k$ | Mean correct, four fixed instruments |
|---|---:|---:|---:|
| Exponential | 512 | 64 | 61.62% |
| Cube | 256 | 64 | 53.61% |
| Common skewness | 256 | 64 | 51.68% |

The common-skewness rule includes its nonzero reference fourth cumulant. An initial implementation omitted that centering term. The recorded run is corrected and a direct enumeration of subsets now cross-checks the power-sum algorithm. For each instrument there are 512 draws per law. Four instruments and one dimension per pair are insufficient for estimating the convergence rate or a limiting accuracy.

A separate rational test uses $n=8,k=4$ and density $(1+\varepsilon H_4(x_1))(1+\varepsilon H_4(x_2))$ relative to the Gaussian. The program computes the averaged squared projected likelihood both by contraction of real Hermite tensors and by the two-by-two integral. Both give

$$
1+\frac{1704}{245}\varepsilon^2+\frac{1498720}{77077}\varepsilon^4 .
$$

The two calculations share beta moments of a principal block of a random orthogonal projection. To obtain them, condition on the projection length of the first coordinate. The remaining direction is uniform in its orthogonal complement, and the residual plane is Haar in dimension $n-2$. This gives the three independent scalar beta variables in the code. Agreement tests the finite transform and its normalization, leaving the asymptotic tail proof for mathematical review.
