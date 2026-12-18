# A two-by-two integral and a sharp transition for product measures

**Proof draft, 18 December 2026.** This note argues for the full conclusion of [05](05-decision.md) under additional hypotheses. It includes the uniform cube against a Gaussian, and examples for every fixed $d\ge3$. The two-dimensional integral is for the average of a squared likelihood. Section 5 explains why that particular average can prove an assertion about a known typical instrument. This is a research draft pending independent verification and a broader priority search.

## 1. A product theorem

Let $\gamma$ be the real standard Gaussian, $P$ an isotropic probability law on the line with density in $L^2(\gamma)$ **relative to** $\gamma$, and a finite Poincaré constant. Assume its moments agree with the Gaussian through order $d-1$, $d\ge3$, and write $\Delta=\mathbb E_P H_d(X)\ne0$, where $H_d$ is the probabilists' Hermite polynomial. Set

$$
F(z)=\mathbb E_P e^{zX-z^2/2}.
$$

It is entire by Cauchy–Schwarz. For a real symmetric $2\times2$ matrix $0\le B\le I$, define

$$
m(B)=\mathbb E\left|F((x+iy)/\sqrt2)\right|^2,\qquad (x,y)\sim N(0,B).
$$

Assume

```math
\sup_{0<B<I}m(B)<\infty,\qquad
\sup_{\substack{0<B<I\\ \|B\|\ge\eta}}
m(B)\det(I-B)^{1/2}<1\quad(0<\eta<1). \tag{1}
```

Here $\Vert \cdot\Vert$ is operator norm. See §6 for tests of (1).

**Claim.** For $\mu_n=\gamma^{\otimes n},\nu_n=P^{\otimes n}$ and $k/n^{1-1/d}\to c\in[0,\infty)$, the optimal equal-prior success probability for a typical known random projection tends to

$$
\Phi(\theta/2),\qquad \theta^2=c^d\Delta^2/d!.
$$

The convergence is in probability over the projection. Moreover for the projected likelihood $L_E=d\nu _ {n,E}/d\mu _ {n,E}$,

$$
\mathbb E_E\int L_E^2\thinspace d\mu _ {n,E}\longrightarrow e^{\theta^2}. \tag{2}
$$

We prove (2) below for $k\to\infty$ with $k=o(n)$ in the stated scaling. Bounded $k$ follows by increasing $k$ to a diverging sequence still below the critical scale and using contraction under further projection. Above the scale, the [lower bound](achievability.md) alone gives success tending to one. These assertions require neither independence of tests with different $E$ nor knowledge of the hidden sample.

## 2. Why a matrix of size two is enough

For any real density $f\in L^2(\gamma_n)$ define

$$
\mathcal B f(z)=\int e^{z\cdot x-z\cdot z/2}f(x)\thinspace d\gamma_n(x).
$$

Here $z\cdot z$ is bilinear. The Gaussian Hilbert-space identity

$$
\int |f|^2\thinspace d\gamma_n=\mathbb E|\mathcal B f(Z)|^2
$$

uses $Z=(X+iY)/\sqrt2$ for independent standard real Gaussian vectors. Indeed each Hermite monomial $H _ \alpha$ goes to $z^\alpha$ and both orthogonal systems have squared norms $\alpha!$. Extend by density, with point evaluation continuous by Cauchy–Schwarz. For a marginal the transform is the restriction to the complexified subspace. This is the elementary polynomial form of the Segal–Bargmann identity.

Let $E$ be Haar and draw the two independent real Gaussian columns in $E$. The resulting $n\times2$ matrix $A$ has a left invariant law. Its Gram matrix $S=A^\top A$ has the law of that of a $k\times2$ standard normal matrix. The density on the three independent Gram entries is proportional to

$$
\det(S)^{(k-3)/2} e^{-\mathrm{tr}(S)/2},\quad S>0 .
$$

For a direct derivation take the squared norm $a$ of the first column, the standard normal scalar $h$ along it of the second, and the remaining squared norm $b$. These are independent $\chi_k^2,N(0,1),\chi _ {k-1}^2$. The Gram entries are $(a,\sqrt a\thinspace h,h^2+b)$ with Jacobian $\sqrt a$. Conditional on $S$, left invariance determines the uniform frame. Thus relative to an ambient $n\times2$ standard normal matrix the density is proportional to $\det(S)^{-(n-k)/2}$.

For $k,n-k\ge2$, use the positive integral

$$
\det(S)^{-(n-k)/2}\propto\int _ {T>0}
\det(T)^{(n-k-3)/2}\exp(-\mathrm{tr}(ST)/2)\thinspace dT .
$$

Congruence by $S^{-1/2}$ proves this, since congruence by a positive two-by-two matrix $C$ multiplies symmetric volume by $\det(C)^3$, as seen in diagonal coordinates. Finiteness at $S=I$ follows from the Gram density. Conditional on $T$, the rows of $A$ now become independent with covariance $B=(I+T)^{-1}$. Normalization of their Gaussian densities supplies $\det(I+T)^{-n/2}$. The change $T=B^{-1}-I$ contributes $\det(B)^{-3}$. Thus $B$ has density proportional to

$$
w _ {n,k}(B)=\det(B)^{(k-3)/2}\det(I-B)^{(n-k-3)/2},\qquad 0<B<I . \tag{3}
$$

This is a matrix beta law. For a product input the transform factors, and hence

$$
\boxed{\displaystyle
 \mathbb E_E\int L_E^2\thinspace d\mu _ {n,E}
 =\frac{\int _ {0<B<I} m(B)^n w _ {n,k}(B)\thinspace dB}{\int _ {0<B<I}w _ {n,k}(B)\thinspace dB}.} \tag{4}
$$

All integrations used to form the mixture have nonnegative integrands. For a general $f$, the same formula holds with $m^n$ replaced by the expectation of $|\mathcal B f|^2$ over $n$ independent real pairs of covariance $B$. No product assumption is needed until that last factorization. These formulas are for random real projections, hence the matrix of size two even though the input dimension diverges.

## 3. The small matrix calculation

Put $r=(k-3)/(n-6)$, $D=B-rI$ and $s=\Vert D\Vert$. Here $k\to\infty$, $k=o(n)$, so eventually $0<r<1/2$. With $Z=(x+iy)/\sqrt2$,

$$
\mathbb E|Z|^2=\mathrm{tr}B/2,\qquad
\mathbb E Z^2=(B _ {11}-B _ {22}+2iB _ {12})/2 .
$$

The latter is $O(s)$. Since $F(z)=1+\Delta z^d/d!+O(z^{d+1})$, Gaussian moments give, for $\Vert B\Vert$ sufficiently small,

$$
m(B)=1+\frac{\Delta^2}{d!}r^d+
 O_P\big(s^2+s(r+s)^{d-1}+(r+s)^{d+1}\big). \tag{5}
$$

The subscript on $O_P$ denotes dependence on the fixed law, not stochastic order. To verify (5), expand $|F|^2$ through total degree $2d+1$. Pure terms of odd degree vanish. An even pure term of degree $2j\ge d$ is a multiple of $(\mathbb E Z^2)^j$ or its conjugate, with $j\ge2$. The only mixed contribution up to degree $2d$ is $\Delta^2\mathbb E|Z|^{2d}/(d!)^2$, equal at $rI$ to $\Delta^2 r^d/d!$. The difference is bounded by homogeneity of its degree $d$ polynomial in $B$. The remaining terms are bounded as claimed by Taylor on a fixed disk and the exponential Gaussian tail outside it. In detail $|F(z)|\le\Vert dP/d\gamma\Vert _ 2\thinspace e^{|z|^2/2}$ by Cauchy–Schwarz, and $|Z|^2\le\Vert B\Vert |G|^2/2$ in a coupling with a standard real Gaussian pair $G$.

On the local scale $D=\sqrt{r/(n-6)}\thinspace U$ for fixed symmetric $U$, $s/r\to0$ and $ns^2\to0$. Equation (5) implies $m(B)^n\to e^{\theta^2}$. We also need a bound outside that scale.

## 4. Tail control, including rare instruments

Write $N=n-6$. The ratio of (3) to its maximum at $rI$ is

$$
\exp\left(-\frac N2\sum _ {i=1}^2
  \left[r\log\frac{r}{b_i}+(1-r)\log\frac{1-r}{1-b_i}\right]\right)
$$

for eigenvalues $b_i$ of $B$. Each bracket is at least $(b_i-r)^2/(2\max(b_i,r))$ by integrating the derivative $(b-r)/(b(1-b))$ from $r$. Thus the ratio is at most $\exp[-Ns^2/(4(r+s))]$. For fixed $U$ in the rescaling of §3 it tends to $\exp(-\mathrm{tr}(U^2)/4)$ by Taylor expansion.

For sufficiently small $\eta>0$ and $\Vert B\Vert \le\eta$, (5) gives $\log m(B)\le C_P(r^d+s^2)$, using $s r^{d-1}\le(s^2+r^{2d-2})/2$. Choose $\eta$ small enough, then $n$ large enough, to absorb $C_Pns^2$ into half of the negative exponent above. Since $nr^d$ stays bounded, the rescaled integrand divided by $w _ {n,k}(rI)$ is at most

$$
C'\exp\left(-\frac{\Vert U\Vert ^2}{8(1+\Vert U\Vert /\sqrt{Nr})}\right)
\le C'\exp\left(-\frac{\Vert U\Vert ^2}{8(1+\Vert U\Vert )}\right).
$$

This is integrable in three real dimensions. It also bounds the unweighted integrand after increasing $C'$. On $\Vert B\Vert \ge\eta$, write the numerator integrand as

$$
\det(B)^{(k-3)/2}
 \big[m(B)\sqrt{\det(I-B)}\big]^{n-k-3}m(B)^{k+3}.
$$

By (1) this is exponentially small in $n$. The denominator integrand satisfies the analogous bound with $m=1$. Division by $w _ {n,k}(rI)(r/N)^{3/2}=\exp(-o(n))$ does not affect that conclusion. Dominated convergence in (4) proves (2).

## 5. Why this pins down *all* tests

Use the statistic $S$ in (D) of [the proof of achievability](achievability.md) for the known Gaussian matrix instrument. Work under the joint law of matrix and sample. Under the null $S\Rightarrow Z\sim N(0,\theta^2)$, and under the alternative $S\Rightarrow N(\theta^2,\theta^2)$. Write $L$ for the conditional likelihood of the alternative given the instrument, evaluated at the observation. For any fixed $M$ use $h_M(s)=\min(M,\exp(s-\theta^2/2))$. By bounded convergence in distribution and (2),

$$
\lim_n\mathbb E_0(L-h_M(S))^2
=e^{\theta^2}-2\mathbb E[e^{Z-\theta^2/2}h_M(Z)]+\mathbb E h_M(Z)^2
=\mathbb E(e^{Z-\theta^2/2}-h_M(Z))^2 .
$$

The last quantity tends to zero as $M\to\infty$. This avoids assuming exponential moments of a degree $d$ polynomial of Gaussian variables. In particular $\tfrac12\mathbb E_0|L-1|\to2\Phi(\theta/2)-1$. This is average conditional TV because the instrument law is the same under both hypotheses. Combining the resulting upper bound in mean with (A), a lower bound in probability, and boundedness proves convergence in probability of the optimal success to $\Phi(\theta/2)$. If $\theta=0$, (2) directly gives TV going to zero by Cauchy–Schwarz.

## 6. Nonempty classes of examples

**Uniform cube.** Let $P$ be uniform on $[-\sqrt3,\sqrt3]$. Here $d=4$, $\Delta=-6/5$. With $z=(x+iy)/\sqrt2$,

$$
F(z)=e^{-z^2/2}\frac{\sinh(\sqrt3 z)}{\sqrt3 z}.
$$

For real $t$, $M(t)=\mathbb E e^{tX}\le e^{t^2/2}$ by comparing the coefficients $3^j/(2j+1)!\le1/(2^j j!)$ term by term. Hence $|F(z)|^2\le e^{y^2/2}$. The inequality is strict at every nonzero $z$, by strictness in the real bound for $x\ne0$ and the strict characteristic-function bound for $x=0$, $y\ne0$. Also

$$
|F(z)|^2\le C\thinspace e^{y^2/2}/(1+y^2)
$$

by the explicit formula for $|y|>1$, since $\exp(-x^2/2+\sqrt6 |x|)$ is bounded, and by the previous bound otherwise. This gives boundedness and continuity of $m(B)$ on the closed matrix interval by uniform tail truncation. Indeed for $B _ {22}\le1/2$ there is a uniform exponential tail in $y$, and for $B _ {22}\ge1/2$ the weighted tail is bounded by a constant times $\int _ {|y|>T}(1+y^2)^{-1}dy$. On bounded $y$ the integrand is bounded uniformly in $x$. For $B\ne0$ with $B _ {22}<1$,

$$
m(B)\sqrt{\det(I-B)}
 <\sqrt{\det(I-B)/(1-B _ {22})}\le1.
$$

If $B _ {22}=1$ the determinant vanishes. Compactness proves (1). Thus the cube has the predicted critical success $\Phi(\sqrt{3/50}\thinspace c^2/2)$.

**An example for every order.** Let $m_0$ be the smallest even integer $\ge d$. Use the law with density relative to the Gaussian

$$
1+\varepsilon p(x),\qquad
p=H_d\ \text{for even }d,\qquad p=H_d+H _ {d+1}\ \text{for odd }d .
$$

This is isotropic, matches moments through $d-1$ and has $\Delta=d!\varepsilon$. For sufficiently small fixed $\varepsilon>0$ it is positive and strongly log-concave. Indeed $p\ge c|x|^{m_0}-C$, and $\varepsilon |p''|/(1+\varepsilon p)=O(\varepsilon^{2/m_0})$ uniformly, bounding the second derivative of the log correction from above. A one-dimensional Poincaré bound follows, for instance from the Brascamp–Lieb inequality. Here $F=1+\varepsilon p _ {\rm pow}$, replacing each $H_j$ by $z^j$. Gaussian moments give $|m(B)-1|\le C_d\varepsilon\Vert B\Vert ^2$ on the closed interval for $0<\varepsilon\le1$. The lowest possible pure even degree is four. Since $\sqrt{\det(I-B)}\le1-\Vert B\Vert /2$, (1) holds for small enough fixed $\varepsilon$.

**Where the method stops.** Already for the centered exponential law the density relative to the Gaussian is outside $L^2$. A nonzero linear combination of independent centered exponentials has at least one tail bounded below by a decaying exponential, by keeping all but one coordinate bounded. A finite Gaussian second moment of the likelihood would force a Gaussian tail bound by Cauchy–Schwarz. Thus even one nontrivial projected direction defeats this second-moment method. The decision problem still makes sense, as does the lower bound. See [the truncation method](truncation.md) for these tails and the separate [general proof attempt](removal.md).

[Checks](verify.py) · [record](checks.txt) · [prior work](sources.md)
