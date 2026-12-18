# Reproduction and failure tests

All times use the units of [08](proposal.md). The calculations are exploratory. The scripts use Python 3.13.5, NumPy 2.4.2 and SciPy 1.15.3 here, on macOS arm64. For the gas use Apple clang 21.0.0, C++17, optimization level 3 and floating-point contraction off. The [precision test](precision.py) additionally requires Boost.Multiprecision headers. The generator for the gas is C++ mt19937_64 with standard library distributions. These distributions need not give identical draws across library implementations. The CSV records the actual seed for each group. Within a group the generator advances across trials.

Run the following in a fresh copy of this folder. The first group of commands reads the existing gas runs. The second **regenerates and overwrites** simulation files.

~~~sh
python3 verify.py
python3 statistics8.py
python3 contrast.py summary
python3 precision.py summary
python3 kernel.py
python3 tube.py
~~~

~~~sh
python3 simulate.py
python3 holdout.py
python3 contrast.py
python3 statistics8.py
python3 precision.py
~~~

## Fixing predictions and controls

The local digests [frozen](frozen.sha256), [holdout](holdout.sha256) and [contrast](contrast.sha256) cover the proposal and the two later experiment specifications. The proposal preceded the direct simulations. Small exploratory trials at 256, 1,024 and 4,096 were excluded from the tabulations. The [extension](holdout.md) was chosen after the first six groups and the [speed test](contrast.md) after examining the width comparison. Hashes check file identity, without providing third-party timestamps.

[Kernel solver](kernel.py) and [output](kernel.txt). For the two ideal trees compute $d_v(s)=1-\mathbb E_v\exp(-e^sW)$ with entrance $d_v\sim e^s h(v)$ at negative infinity. Condition on the first collision. The derivative with respect to $s$, times $\lambda$, is the one-event generator for survival transforms expressed in $d$. The common linear term is $Ld$. For B subtract the integrated products $d'd _ {\ast}'+dd _ {\ast}$. For F subtract $d'd _ {\ast}'+d _ {\ast}(d'+d _ {\ast}'-d'd _ {\ast}')$. We approximate the radial speed variable on a uniform grid, interpolate outgoing values linearly and clip to the cutoff. Both cosines use Gauss–Legendre quadrature. Time stepping uses classical RK4. The three grids give $\lambda$ from 14.74325 to 14.73389 and widths from 0.195965 to 0.196019. The mean shift integrates $(\mathbb E e^{-uW_F})^{2m}-e^{-2mu}$ against $du/u$ over a finite log window. These are approximations with no certified error bar. The quadrature uses no fitted gas data.

[Tube solver](tube.py) and [output](tube.txt). Check the geometry of [the first hit](first-hit.md) separately. Tilt the Gaussian relative velocity $g$ by $|g|$, sample uniformly in $D_x(g)$ and ask whether the point lies within unit distance of the other segment. The tilt changes $|g|^2/2$ from chi-square with three degrees of freedom to four. Conditional on $g$, $\tilde g$ is Gaussian with mean $g/2$ and covariance $3I/2$. With intersection probability $p$ under this construction, the estimate of $f$ is $4\sqrt\pi(2-p)$. One million draws use NumPy default_rng seed 20261218. Shared draws correlate the rows. This tests the geometric integral only.

## Gas simulator and initial positions

[Source](spheres.cpp) uses a periodic cell grid of width larger than the diameter. It schedules cell exits and incoming contacts of neighboring pairs. A generation counter invalidates obsolete events. Each run checks energy and momentum, and each collision checks contact and relative motion. The first two trials of each group also check all final separations. The first trial checks identical input and reversal over 0.025 time units. The maximum recorded conservation diagnostic over the 14 groups was $1.663\times10^{-14}$, rounded up. It is the larger of relative energy error and momentum error divided by the square root of the initial sum of squared speeds. Conservation alone cannot certify a trajectory.

The two flows are integrated separately. The event logs for the same labels must agree exactly in time until a changed path reaches them. The code rejects an unexplained split, checks the final states of survivors and compares threshold counts using integer arithmetic. All reported crossings occur before their simulation horizon. The shared coordinate convention makes comparison possible in floating point. There is no proof of shadowing by the exact real trajectory.

Positions start with sequential nonoverlap rejection, followed by $100N$ random single-label conditional updates. Here is a bound for the ideal continuous sampler. Put $v_d=4\pi/(3N^{3/2})$. A conditional support has volume at least $1-(N-1)v_d$. Moving $r$ other centers changes either one-sided difference by volume at most $rv_d$, so the total variation distance of the conditional uniforms is at most $rv_d/(1-(N-1)v_d)$. Couple to an equilibrium chain by selecting the same label and maximally coupling its redraw. Writing $\rho=(N-1)v_d/(1-(N-1)v_d)$, the expected Hamming distance contracts by a factor at most $1-(1-\rho)/N$ per step. Indeed, summing the number of other mismatches over the chosen label counts each mismatch $N-1$ times. Thus the distance to equilibrium in total variation is at most $N\exp[-100(1-\rho)]$, below $10^{-23}$ for all the tabulated sizes from 256 through 16,384. This does not bound finite precision or pseudorandomness errors. Selecting the first $m$ labels is equivalent to uniform selection at ideal equilibrium by exchangeability.

## Results and what weakens them

The 914 primary pairs of gas runs give the following [summary](statistics.txt). The width is the time between reaching 80% and 20% survival. SD is the sample standard deviation across trials.

| N | m | Runs | Mean width | SD of width | SD of time to 50% |
|---:|---:|---:|---:|---:|---:|
| 256 | 1 | 300 | 0.230061 | 0.018996 | 0.094698 |
| 1,024 | 1 | 196 | 0.225026 | 0.009989 | 0.093089 |
| 4,096 | 1 | 110 | 0.215587 | 0.005692 | 0.071917 |
| 16,384 | 1 | 34 | 0.209676 | 0.003148 | 0.074176 |
| 256 | 16 | 110 | 0.221514 | 0.017604 | 0.023040 |
| 1,024 | 32 | 90 | 0.217451 | 0.008770 | 0.013644 |
| 4,096 | 64 | 50 | 0.210057 | 0.003545 | 0.009387 |
| 16,384 | 128 | 24 | 0.202579 | 0.002182 | 0.007468 |

All six directional comparisons in the extension moved as forecast. They share runs and are correlated. The two largest-size widths remain 6.97% and 3.35% above 0.1960194. The [constant-rate control](control.md) gives 0.1955332. The data cannot distinguish these limits. For one seed the mean of $\lambda T _ {50}-\log N$ at the largest size is 1.2005 with descriptive standard error 0.1874. The tree estimate for the mean of the limiting variable is 0.7242. For 128 seeds, centering by $\log(N/m)$ instead gives 0.3694 with standard error 0.0225 against a growing-seed limit of 0.0815. Distributional convergence alone does not imply convergence of means.

The 400 [extra pairs](contrast.txt) use changed preparation. The slow minus fast mean delay at half survival fell from 0.064295 through 0.056277 to 0.049985 with final standard error 0.001473. The last value is still about 29% above the predicted limiting delay of 0.038776. The width difference fell from 0.010013 to 0.002524. Energy density also changes by order $m/N$ under the conditioning. Neither the directional effect nor its numerical size proves the equilibrium conjecture.

**Precision risk.** [Paired replays](precision.csv) of 124 of the same inputs compare 53-bit with 113-bit significands in the same integration algorithm. We recompute the double side and compare with the original archived crossings to within $10^{-11}$. The initial samples remain binary64. The horizon for replay is 1.1. At 4,096 and one seed, the mean absolute width difference over 12 replays is 0.003614. For 64 seeds at that size it is below $10^{-9}$. At 16,384 and one seed, in just four replays the median first disagreement of the ordered collision labels in either copy is at time 0.2741. The mean absolute width difference is 0.002859, comparable to the full group's 0.003148 SD. See [all precision results](precision.txt). The longer trajectories are sensitive to numerical precision. These checks neither quantify population bias nor certify the higher precision results. A claim about concentration based only on the observed standard deviations would be premature.
