# One fresh random reading under a conditional law

**Proof draft for the noise comparison.** The estimate is uniform over the input law under the stated bounds. No product structure is assumed. Gaussian noise of standard deviation at least $n^{-4}$ avoids any unbounded Fourier tail. Constants in this note may depend on a chosen fixed precision.

Let $Z$ have mean zero, covariance $C$ with $\Vert C\Vert _ {\rm op}\le2$ and $\mathrm{tr}C\ge n/2$, and a bounded Poincaré constant. Take $u\sim N(0,I_n/n)$ independent and known, $\xi$ an independent unobserved standard normal, and

$$
T=u^\top Z+\sigma\xi,\qquad n^{-4}\le\sigma\le1,\quad
v=u^\top C u+\sigma^2,\qquad h=Cu.
$$

The input is fixed before $u$. Write $p$ for the conditional density of $T$ given $u$, $\varphi_v$ for the centered Gaussian density of variance $v$. All norms of vectors are Euclidean, and of matrices are operator norms unless specified.

**Claim.** For any fixed $0<\gamma<1/8$ and $D>0$, except for $u$ of probability $O(n^{-D})$, $1/4\le v\le 6$, $\Vert u\Vert \le 3/2$, and on $|y|\le B\sqrt{\log n}$, for any fixed $B$,

```math
\begin{aligned}
p(y)/\varphi_v(y)&=1+O(n^{-1/2+\gamma}),\\
\mathbb E[Z\mid u,T=y]&=hy/v+O(n^{-1/2+\gamma}),\\
\mathrm{Cov}(Z\mid u,T=y)&=C-hh^\top/v+O(n^{-1/2+\gamma}).
\end{aligned}\tag{1}
```

The variance bound and norm bound follow from the Gaussian squared-norm Chernoff inequality, or directly by multiplying $\mathbb E e^{s\lambda(g^2-1)}=e^{-s\lambda}(1-2s\lambda)^{-1/2}$ over eigenvalues $0\le\lambda\le2$. For $B$ sufficiently large depending on $D$, integrating the density estimate alone does not justify a tail of order $n^{-D}$. The proof below gives the stronger tail statement $\Pr(|T|>B\sqrt{\log n}\mid u)=O(n^{-D})$ on the good rows. In particular

$$
1-\int\sqrt{p\thinspace\varphi_v}=O(n^{-1+2\gamma}) \tag{2}
$$

when $D\ge2$, by squaring the difference of square roots.

## 1. Low frequencies to arbitrary accuracy

The input has uniformly bounded moments of every fixed order along unit directions. Apply Poincaré repeatedly to powers of a linear functional, as in §4 of [the noisy comparison](noisy.md). Similarly $\mathbb E|\Vert Z\Vert -\mathbb E\Vert Z\Vert |^q\le C_q$ for each fixed $q$ by the same argument with Lipschitz norm one. This also applies to a difference of independent copies by tensorization. All nontrivial splits of every fixed cumulant $\kappa_j$ have bounded operator norm by [the Appell argument](achievability.md), which requires only Poincaré and bounded covariance for this assertion.

For every fixed $j\ge3$, with exceptional probability $O(n^{-D})$,

$$
\Vert \kappa_j(\cdot,\cdot,u,\ldots,u)\Vert \le n^{-1/2+\gamma/4} \tag{3}
$$

for large $n$. Apply [compression estimate (4)](compression.md) to one slot with one Gaussian row of variance $1/n$ in each coordinate. In that proof the rectangular Gaussian series has both variance parameters $O(1/n)$, so a threshold $C _ {j,D}\sqrt{\log n/n}$ suffices directly by [Tropp, Corollary 4.2](https://arxiv.org/pdf/1004.4389#page=15). Keep one free index on each side and contract the other slots with $u$, using its bounded norm. This includes the cases with one or zero remaining free indices by further contraction. No independence of the repeated $u$ is needed.

Here is a finite expansion justifying Fourier inversion. Take $U=Z$ or $U=ZZ^\top-C$. With $\phi(s)=\mathbb E[e^{isT}\mid u]$, the integration-by-parts construction in [§2 of the compression note](compression.md) for the centered tensor $U$ yields

$$
\mathbb E[Ue^{isT}\mid u]=
 \left(\sum _ {j=1}^R\frac{(is)^j}{j!}
 \mathbb E[U\thinspace W_j^Z(Z)(u,\ldots,u)]\right)\phi(s)+E_U(s).
 \tag{4}
$$

Here $W_j^Z$ is the input Appell tensor. Testing the iterated representation on polynomials identifies the coefficients, also for a nonisotropic $Z$. At order $m=R+1$, the remainder is bounded by $|s|^m$ times the $L^2(Z)$ Hilbert–Schmidt norm of $V_m(u,\ldots,u)$, with $V_m$ independent of $u$ and norm before contraction at most $C_m n$. There is no loss from dividing by a Gaussian noise scale in this calculation.

For specificity, for any chosen precision $J>0$, choose $R$ sufficiently large depending on $J,D$. Uniformly on $|s|\le n^{1/16}$ these remainders are $O(n^{-J})$ except on a set of rows of probability $O(n^{-D})$. Indeed the pairing proof of [compression (1)](compression.md) with a single Gaussian row bounds the expected squared contracted norm by $C_m n^{2-\lceil m/2\rceil}$. Markov bounds it by $C_m n^{2+D-\lceil m/2\rceil}$ outside that exceptional set. Choose $m$ with $1+D/2-\lceil m/2\rceil/2+m/16<-J$. This choice is finite. All subsequent uses of (3) are through fixed orders only.

Write

$$
b(s)=\sum _ {j=1}^R \kappa _ {j+1}(\cdot,u^j)(is)^j/j!,\qquad
L(s)=\sum _ {j=1}^R \kappa _ {j+2}(\cdot,\cdot,u^j)(is)^j/j!,
$$

where $u^j$ denotes $j$ copies. The coefficients in (4) for $Z$ give $b(s)$, and for $ZZ^\top-C$ give $L(s)+[b(s)b(s)^\top] _ {\le R}$. This follows by formally differentiating the input moment series twice and dividing by it. The transpose is bilinear. Gaussian integration for the independent noise and the first identity imply

$$
\phi'(s)=(-v s+P'(s))\phi(s)+O(n^{-J}),\qquad
P(s)=\sum _ {j=3}^{R+1}\kappa_j(u^j)(is)^j/j!.
$$

By (3) all coefficients of $P$, $b(s)-ish$ and $L$ have norm bounded by $C_R n^{-1/2+\gamma/4}$. On $|s|\le H=\sqrt{K\log n}$ the integrating factor from $s_0$ to $s$, $0\le s_0\le s$, has modulus at most two for large $n$, since the real Gaussian part is decreasing and $\sup|P|=o(1)$. Negative $s$ follows by conjugation. Hence

$$
\phi(s)=e^{-vs^2/2}e^{P(s)}+O(Hn^{-J}).
$$

Taylor expand $e^{P(s)}$ to any required fixed precision on this interval, choosing the number of terms sufficiently large. Combining with (4) gives, for the scalar, vector and raw matrix Fourier transforms, $e^{-vs^2/2}$ times the respective leading polynomials

$$
1,\qquad ish,\qquad C-s^2hh^\top
$$

plus the same Gaussian times fixed-degree polynomials with coefficients $O(n^{-1/2+\gamma/4})$ and an arbitrarily small additive power error. Every scalar correction has zero constant term. One may take $J$ larger than the desired error exponent by ten before choosing $R$. Fixed powers of $\log n$ then cost less than one power of $n$ eventually. The intermediate endpoint $n^{1/16}$ in (4) only provides slack. No differential equation is used beyond $H$.

## 2. The remaining frequencies

For $U=1,Z,ZZ^\top$, let $Z'$ be an independent copy with corresponding $U'$. Averaging the squared Hilbert–Schmidt norm of the Fourier transform over $u$ gives

$$
e^{-\sigma^2s^2}
\mathbb E\big[\langle U,U'\rangle e^{-s^2\Vert Z-Z'\Vert ^2/(2n)}\big]
\le C n^2 e^{-\sigma^2s^2}(e^{-c_0 s^2}+C_q n^{-q}).
$$

Indeed $\mathbb E\Vert Z-Z'\Vert ^2\ge n$ and its norm has bounded centered moments of every fixed order. The event $\Vert Z-Z'\Vert <\sqrt n/2$ has probability smaller than any prescribed inverse power by taking sufficiently many moments. Apply Cauchy–Schwarz there, with the elementary fourth moment bounds on $\Vert U\Vert$. Constants may depend on the requested $q$. Taking square roots and integrating over $|s|>H$ costs at most $C n$ times a Gaussian tail plus $C_q n^{5-q/2}$ because $\sigma^{-1}\le n^4$. Choose $q,K$ large and apply Markov so that the tail integral is at most any requested inverse power with exceptional probability $O(n^{-D})$. The polynomial Gaussian approximations have the same negligible tails by increasing $K$. The choice of $K$ does not affect fixed-degree low-frequency estimates.

## 3. Inversion and the tails of the reading

Fourier inversion of $(is)^j e^{-vs^2/2}$ gives $(-1)^j\varphi_v^{(j)}$. Thus, uniformly on the whole line, each of the three weighted densities equals the leading density plus $\varphi_v$ times a polynomial of fixed degree with coefficients $O(n^{-1/2+\gamma/4})$, plus an error of size $O(n^{-J_0})$ for any preassigned $J_0$ with the above choices. The leading densities divided by $\varphi_v$ are

$$
1,\quad yh/v,\quad C+hh^\top(y^2/v^2-1/v).
$$

The scalar polynomial correction integrates to zero against $\varphi_v$, by the zero constant Fourier coefficient. Choose first $B$ large enough that the Gaussian polynomial tails beyond $B\sqrt{\log n}$ are $O(n^{-D-1})$ for every fixed degree, using $v\le6$. Then take $J_0>D+2B^2+5$, using $v\ge1/4$. Integrate the scalar approximation on the central interval and subtract from one to prove the stated tail bound. On that interval division by $\varphi_v$ and then by $p/\varphi_v$ gives (1), subtracting the conditional mean outer product for the covariance. All fixed powers of $\log n$ are absorbed in the slack from $\gamma/4$ to $\gamma$.

These estimates concern a fresh row independent of a possibly random conditional input. They apply conditionally whenever that input has the indicated Poincaré bound, trace and operator norm. The [matrix argument](sections.md) is needed to keep those hypotheses through many observations.
