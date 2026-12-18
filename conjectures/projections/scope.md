# Scope, a boundary counterexample and fixed-order consequences

## 1. A boundary where the two instruments disagree

In [06](06-instruments.md) let $k/n\to r_0\in(0,1)$. Compare the standard Gaussian with the uniform ball of radius $\sqrt{n+2}$ in $\mathbb R^n$. Both are isotropic and log-concave. They are rotation invariant, so a known orientation makes no difference and the squared radius of the output is sufficient.

Under P, the Gaussian squared radius is $\chi^2_k$, and for the ball it is $(n+2)\mathrm{Beta}(k/2,(n+2-k)/2)$. The latter follows by taking the first $n$ coordinates of the uniform sphere in $n+2$ dimensions and using the ratio of independent chi-squares. Center at $k$ and divide by $\sqrt{2k}$. The two limiting laws are $N(0,1)$ and $N(0,1-r_0)$ in total variation. For detail, each centered and standardized chi-square converges in TV to the standard Gaussian by inserting Stirling's formula into its density and applying Scheffé's lemma. For the beta law use the same substitution in the density

$$
\frac{\sqrt{2k}}{n+2}
\frac{\Gamma((n+2)/2)}{\Gamma(k/2)\Gamma((n+2-k)/2)}
x^{k/2-1}(1-x)^{(n+2-k)/2-1},\quad
x=\frac{k+z\sqrt{2k}}{n+2}.
$$

With $p=k/(n+2)$ the exponential factor is $\exp[-(n+2)D(p\Vert x)/2]$, where $D(p\Vert x)=p\log(p/x)+(1-p)\log((1-p)/(1-x))$. Taylor expansion gives exponent $-z^2/[2(1-r_0)]+o(1)$ at each fixed $z$ and Stirling gives prefactor $1/\sqrt{2\pi(1-r_0)}+o(1)$. Scheffé applies.

Under N, center the squared radius at $n$ and divide by $\sqrt{2n}$. For the ball input, let $R=\Vert X\Vert$, $Z$ a scalar standard normal and $W\sim\chi^2 _ {n-1}$ mutually independent, and put $r=k/n$. The normalized statistic has the law of

$$
(1-r)\frac{W-(n-1)}{\sqrt{2n}}+
\frac{r(R^2-n)+2\sqrt{r(1-r)}RZ+(1-r)(Z^2-1)}{\sqrt{2n}} .
$$

Here $R^2=(n+2)U^{2/n}$ in law for $U$ uniform on $[0,1]$, so $R^2-n=O _ {\mathbb P}(1)$. The first term converges in TV to $N(0,(1-r_0)^2)$. It is independent of the second, which tends in law to $N(0,2r_0(1-r_0))$. After replacement by the limiting Gaussian, convolution densities converge pointwise by bounded continuity and hence in TV by Scheffé. The limit is $N(0,1-r_0^2)$, whereas the reference gives $N(0,1)$.

For $0<s<1$ define $x_s=\sqrt{-s\log s/(1-s)}$. Optimal success for $N(0,1)$ against $N(0,s)$ is $1/2+\Phi(x_s/\sqrt s)-\Phi(x_s)$ by the two crossings of the densities. It strictly decreases with $s$ by evaluating the central interval of the larger variance alternative under the smaller one. Hence the exact projection is strictly more informative for this pair at every fixed fraction. This does not violate 06, which requires a vanishing fraction.

## 2. The full noisy instrument in the regime of 05

Here the observer sees $\sqrt r X+\sqrt{1-r}\thinspace G$ in the original $n$ dimensions, with $r=k/n$ and $k\sim c n^{1-1/d}$. In this case [the noisy comparison](noisy.md) works without a random frame. We spell out the required changes. Use $a=\sqrt r$, $A=I_n$, $\epsilon=\sqrt{1-r}$. The $d$-th cumulant difference is $r^{d/2}T_n$, with squared norm converging to $c^d\rho$. Higher differences have norm $O(\sqrt n\thinspace r^{j/2})$ and all higher split bounds are $O(r^{j/2})$ for $j\ge3$ by [the input cumulant estimates](achievability.md). For C6, each input derivative in the remainder has a factor $a$, giving the bound $C n^{p/2}r^{(R+1-p)/2}\epsilon^{-(R+1)}$, stronger than the one used there. The free Gaussian indices cost $n^{p-l}$ in squared norm as already allowed. The derivative matrix chain uses $\sqrt n$ in place of $\sqrt k$ in its terminal bound, still sufficient. Vary $a$ continuously between zero and $\sqrt r$ in §5. This gives exactly the same limiting score and posterior experiment as in 05. When $k/n^{1-1/d}\to0$ dominate by any fixed positive $c$ using extra noise and a rescaling.

For a fixed list of laws with matching moments through order $d-1$ and convergent normalized pairwise tensor inner products, take reference-law scores $S_i$ from the noisy comparison with corresponding differences $B_i$ from label 1. Any linear combination has the characteristic function argument of §4 with the combined tensor, after subtracting its mean under the actual label. That mean is the corresponding linear combination of $\langle B_i,B_j\rangle/d!$ under label $j$. The two-label polynomial for $i,j$ relative to $i$ is $S_j-S_i-\langle B_j-B_i,B_i\rangle/d!$. Thus its predicted log odds are $S_j-S_i-(\Vert B_j\Vert ^2-\Vert B_i\Vert ^2)/(2d!)$. The pairwise posterior errors vanish by the noisy comparison. Apply the determinant inequality in [the finite-decision note](regret.md) to obtain uniform risk convergence. For P the [continuation argument](continuation.md) and [finite-decision note](regret.md) give the same claim conditional on the proof of 05. The result remains a proof draft.

## 3. Other extensions and limitations

If both original laws are already of the form $aU_i+\sqrt{1-a^2}\thinspace G$ for a common fixed $0<a<1$ and $U_i$ satisfy the hypotheses of [the noisy result](noisy.md), their exact projection satisfies its formula without adding any further noise. The projected Gaussian is an independent standard Gaussian in the measured space and the $d$-th gap is scaled by $a^d$.

The independent-block argument in [the interpolation note](interpolation.md) also permits independent but nonidentical blocks with a common bound on block dimension, absolute moments of every fixed order, and common lower bounds on the weight and radius of the smooth bump component. Each corresponding pair must be isotropic and match through order $d-1$. Replace $T$ by $T_i$, and $\rho$ by the limit of $\sum_i\Vert T_i\Vert ^2/n$. In the Haar calculation, use the individual tensors $D_i$ already allowed there, and the corresponding signs in the cubic case. This extension does not require an input Poincaré bound.

The [general argument for 05](removal.md) has constants depending on the fixed order $d$. Sending $d$ to infinity with $n$ in those estimates would be unjustified. In [the oscillation example](oscillation.md) the relevant Hermite degrees escape to infinity and the measurement fraction tends to zero slowly. This is one reason 06 has additional mathematical content.
