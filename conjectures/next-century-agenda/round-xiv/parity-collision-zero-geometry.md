# Parity pinching and primorial collisions: exact adversarial models

**Original model constructions and local derivations, Round XIV.** This file separates three different claims: a finite probability polynomial can exhibit the proposed parity zeros; actual arithmetic has exact local collision factors; neither fact alone proves or disproves open UFZT. The Dirichlet boundary implications are proved in [the companion manuscript](ufzt-dirichlet-boundary.md).

## 1. A strictly positive finite polynomial with parity zeros at scale 1/loglog X

Let \(\lambda\to\infty\), let \(m\) be a positive integer with \(m/\lambda^2\to\infty\), and \(p=\lambda/m\). Let \(N_i\) for \(1\le i\le k\) be independent \(\operatorname{Bin}(m,p)\) variables. Define
\[
 A(z)=(1-p+pz)^m,\quad B(z)=A(-z),\quad r=B(1)=(1-2p)^m.
\]
Tilt their product law by \((1+\sigma(-1)^{\sum_i N_i})/(1+\sigma r^k)\) with fixed \(-1<\sigma<1\), \(\sigma\ne0\). This is a probability law with strictly positive coefficients on its full finite box. Its exact joint PGF is
\[
 P_\sigma(\mathbf z)=\frac{\prod_i A(z_i)+\sigma\prod_i B(z_i)}{1+\sigma r^k}.
\]
The parity expectation is \((r^k+\sigma)/(1+\sigma r^k)\to\sigma\). At real \(\mathbf x\in[0,2]^k\), the tilted expectation is between strictly positive fixed multiples of the independent one (by bounded positive density). Thus
\[
 \lambda^{-1}\log P_\sigma(\mathbf x)\to\sum_i(x_i-1)
\]
uniformly there; in particular \(P_\sigma(0)=e^{-k\lambda+O(1)}\). The same pressure and correct corner exponent therefore do **not** imply the zero-free tube.

On the diagonal, put \(R(z)=B(z)/A(z)\). The zeros near 0 solve \(R(z)^k=-1/\sigma\). For any fixed branch of the logarithm of \(-1/\sigma\), let
\[
 w_m=\exp\left(\frac{\operatorname{Log}(-1/\sigma)+2\pi i j}{km}\right),
 \quad z_j=\frac{(1-p)(1-w_m)}{p(1+w_m)}.
\]
For all sufficiently large \(m\), this gives an exact zero and \(A(z_j)\ne0\). Expanding \(w_m\) at 1 yields
\[
 \lambda z_j=-\frac{\operatorname{Log}(-1/\sigma)+2\pi i j}{2k}+o(1).
\]
In particular, for \(k=2\) and odd tilt \(\sigma<0\) there is a negative real zero as well as a conjugate row of zeros approaching the imaginary axis as \(\sigma\to-1\); in the limiting pure-odd model \(\sigma=-1\) the corner atom is exactly zero and the nonzero scaled zeros are \(-\pi i j/2\). For \(\sigma>0\) the closest roots have imaginary parts asymptotic to \(\pm\pi/(2k\lambda)\). Both even and odd biases can produce pinching without changing the leading real pressure. For a sequence \(\sigma\to-1\) retain \(|\log(1+\sigma)|=o(\lambda)\) to keep the correct corner exponent; without this condition the claimed exponent need not survive. With \(\lambda=\log\log X\) these are exactly the scale of zeros sought in the question.

The limiting Poisson picture is correspondingly a normalized sum of exponentials \(e^{k\lambda(z-1)}+\sigma e^{-k\lambda z-k\lambda}\); the exact finite model above avoids claiming a non-polynomial analytic approximation for the integers. Here the exponent is the shifted total prime count, whose parity is unchanged by subtracting two in the Goldbach case. This models a proposed pretentious mechanism; it is not the actual arithmetic \(\omega\)-law at an exceptional character.

## 2. Genuine k-way parity can be invisible to every proper marginal

Let \(k\ge3\), and keep the same independent binomials. For fixed \(0<\epsilon<2^{-k}\) tilt by
\[
 W=1+\epsilon\prod_{i=1}^k\big((-1)^{N_i}-r\big).
\]
Since each centered factor has mean zero and absolute value at most 2, \(W>0\) and \(\mathbb EW=1\). Integrating out **any** coordinate kills the product term, so every proper marginal is exactly the original independent binomial law, not merely asymptotically independent. The full PGF is
\[
 P(\mathbf z)=\prod_i A(z_i)+\epsilon\prod_i(B(z_i)-rA(z_i)).
\]
It again has correct joint real log pressure and corner exponent, by bounded positive density. The diagonal zeros satisfy \((R(z)-r)^k=-1/\epsilon\). Choose
\[
 C_m=r+\epsilon^{-1/k}e^{i\pi/k},\qquad
 w_m=\exp(\operatorname{Log}(C_m)/m),\qquad
 z_m=\frac{(1-p)(1-w_m)}{p(1+w_m)}.
\]
All quantities here are canonical given the chosen root and branch near \(w=1\). Then \(P(z_m,\ldots,z_m)=0\) and
\[
 \lambda z_m\longrightarrow -\frac{\log(1/\epsilon)+i\pi}{2k}.
\]
This is a strict separation from tests of every lower-dimensional projection. Even the joint Gaussian bulk fluctuations agree asymptotically: at \(z_i=e^{iv_i/\sqrt\lambda}\), \(B(z_i)/A(z_i)=\exp(-2\lambda+O(\sqrt\lambda)+o(1))\); the correction tends to zero, while the centered independent binomial characteristic functions converge to those of independent standard normals. Thus finite marginal or CLT evidence cannot certify UFZT.

For actual arithmetic, the [corner diagnostic](ufzt-dirichlet-boundary.md#5-rare-event-diagnostic-at-the-corner-full-joint-fixed-tube) is sharper: if fixed UFZT holds, \(P_X(w/\ell_X)/P_X(0)\to e^{kw}\) on every compact \(w\)-set. A persistently different tilted parity ratio would refute it. Establishing such a ratio from genuine exceptional characters would require estimates relative to the rare-event normalization, not merely unweighted Liouville correlation.

## 3. Exact primorial collision pressure for distinct-prime counts

Choose \(H=\prod_{p\le y}p\) with \(y\ge k\) and \(L_i(n)=n+(i-1)H\), \(1\le i\le k\), on \([X,2X)\), \(H\le X\). These are primitive, distinct, admissible: for \(p\le y\) the roots collide into a single residue; for larger \(p>y\ge k\) they occupy \(k<p\) distinct residues. At a given prime, the exact local factor from Round XIII is
\[
 Q_p(\mathbf z)=p^{-1}\sum_{n\bmod p}\prod_{i:p\mid L_i(n)}z_i
 =\begin{cases}
 1+(Z-1)/p,& p\le y,\\
 1+\sum_i(z_i-1)/p,&p>y,
 \end{cases}\qquad Z=\prod_i z_i.
\]
There is no valuation-power series: \(\omega\) counts each prime once. The same formula holds when \(H\) is a positive power of the primorial. At \(p=2\) the diagonal factor is exactly \((1+z^k)/2\). Its roots \(e^{(2j+1)\pi i/k}\) tend to 1 when \(k\to\infty\). This proves the need for \(k\)-dependent **local** width, not failure of fixed-\(k\) global UFZT.

For any admissible system, even outside this model, each root cluster contributes a single monomial, and
\[
 Q_p=1+\frac1p\sum_{\text{nonempty residue clusters }C}(\prod_{i\in C}z_i-1).
\]
The positive constant coefficient is at least \(1/(k+1)\): if \(p\le k\), admissibility leaves at least one residue, while for \(p>k\) at least \(p-k\) residues survive. For the cube \([0,1]^k\), \(Q_p\ge1/(k+1)\). Within a sup-distance tube \(\delta=1/(8k(k+1))\), telescoping products gives
\[
 |Q_p(\mathbf z)-Q_p(\mathbf x)|\le k\delta(1+\delta)^{k-1}<1/(2(k+1))
\]
for \(\mathbf x\) in the cube within \(\delta\). Thus all local factors lie strictly in the right half-plane, uniformly, even at complete multiway collisions.

On this tube take the analytic logarithm from the real cube, and define the (local model) renormalized Euler product
\[
 \mathcal P_H(\mathbf z)=\prod_p Q_p(\mathbf z)(1-1/p)^{\sum_i(z_i-1)}.
\]
For primes above \(y\) the normalized log factors are \(O_k(p^{-2})\); for \(p\le y\) they equal
\[
 \frac{Z-1-\sum_i(z_i-1)}p+O_k(p^{-2}).
\]
These bounds follow by the convergent Taylor estimate \(\log(1+u)=u+O(u^2)\) for sufficiently large \(p\); finitely many smaller primes give a uniform bounded error since they stay in the right half-plane. Consequently
\[
 \boxed{\log\mathcal P_H(\mathbf z)
  =\left(\prod_i z_i-1-\sum_i(z_i-1)\right)\log\log y+O_k(1).}
\]
For \(k=2\) the coefficient is \((z_1-1)(z_2-1)\), as proposed. For \(k\ge3\) the mixed term has genuine \(k\)-way interactions: at \(\mathbf z=\mathbf1\) each mixed derivative in distinct coordinates of order at least two has leading coefficient 1 times \(\log\log y\), by Cauchy estimates on the uniform analytic remainder. At the corner \(\mathbf z=0\) the local enhancement is \((\log y)^{k-1}e^{O_k(1)}\).

For general moving intercepts with bounded slopes, all bad primes divide the nonzero determinant product of Round XIII, bounded by \(X^{O_k(1)}\) after evaluation at one common interval point. The reciprocal sum of such primes is \(O_k(1+\log\log\log X)\): split at \((\log X)^2\), use the elementary prime harmonic sum below and the logarithmic product bound above. In particular the primorial correction is at most this scale. Chebyshev's classical \(\sum_{p\le y}\log p\gg y\) also gives \(y=O(\log X)\) when \(H\le X\). Thus the primorial drift is subleading relative to \(\ell_X\). It is **not negligible at constant-factor accuracy**, but alone never creates a zero in the fixed local tube. The exact global polynomial is an interval average and need not factor into the infinite local Euler product. No inference of global nonvanishing follows.

## 4. Why hypothetical Siegel parity is not yet an arithmetic zero construction

For squarefree \(n\) coprime to \(q\), \(\chi(n)=(-1)^{\omega(n)}(-1)^{\#\{p\mid n:\chi(p)=+1\}}\). For non-squarefree \(n\) one must instead track odd valuations; for \(p\mid q\) the character vanishes. A strong bias among the *large* primes does not bound the unweighted number of integers divisible by any small exceptional prime, much less that number relative to the rare corner activity weights. Even the squarefree restriction has nonvanishing complement in usual intervals. Requiring a primorial shift could synchronize small-prime divisibility for \(\omega\), but a macroscopic translation budget cannot make the shifts divisible by every prime up to \(q^\alpha\) for fixed \(\alpha>0\). If squares or ramified primes are used in a character comparison, synchronization of valuations and removal of conductor factors also require separate estimates.

The exact models in Sections 1–2 show the mathematical form of a pinching mechanism. The proof in the companion manuscript gets genuine conditional zero-gap information by bypassing, rather than assuming, the missing weighted parity bridge. The most dangerous future falsifier remains actual arithmetic families exhibiting a corner-scale parity or coefficient-ratio defect, or persistent intermediate-scale zeros. No unconditional such sequence has been found here.

## 5. Finite calibration

The companion Python script uses exact integer/rational arithmetic for primorial shifts and parity-model identities, including genuine \(k=3,4,5\) families, exact local coefficient formulas, and finite real-center disk certificates. For a positive-coefficient polynomial,
\[
 |P(\mathbf z)-P(\mathbf x)|\le P(\mathbf x+r\mathbf1)-P(\mathbf x)
 \quad\text{if }\mathbf x\ge0,\quad |z_i-x_i|\le r.
\]
If the right side is strictly smaller than \(P(\mathbf x)\), the whole polydisk is nonvanishing. A grid of mesh \(r\) on each real cube covers the tube of width \(r/2\) by such disks. Every certificate is finite and checks an explicitly specified system; any unsuccessful bound is only a failure of this sufficient test, not a located zero. See [verification.txt](verification.txt).
