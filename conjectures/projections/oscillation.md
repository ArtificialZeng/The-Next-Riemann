# Information escaping every fixed order

**An adversarial example for [the two instruments](06-instruments.md).** Working proof. The pair below has no visible signal at any *fixed* cumulant order on the indicated scale. Both instruments nevertheless have the same nontrivial limiting optimal accuracy. The proof uses the [two-by-two integral](optimality.md) and a second-order Gaussian Poincaré inequality, independently of the general proof attempt for 05.

## 1. The two worlds

Let $r=k/n\to0$ with $r\log n/\log\log n\to\infty$. For example $r\sim1/\sqrt{\log n}$. Work only for sufficiently large $n$. Choose fixed $0<\alpha<1/8$ and $0<v<\infty$. Let $q>0$ be the unique solution

$$
\frac{n\alpha^2}{2q^2} e^{-q(1-r)}=v .
$$

Write $w=\sqrt q$, $\delta=\alpha/q$, $\beta=w e^{-(q-1)/2}$, and take the two scalar densities relative to the standard normal $\varphi$,

$$
1\pm\delta h(x),\qquad h(x)=\sin(wx)-\beta\sin x .
$$

Each world uses $n$ independent copies. The reference law is standard Gaussian. The corrections are odd, so mass and second moment are unchanged. The identity $\mathbb E G\sin(wG)=w e^{-w^2/2}$ gives zero mean. Both densities are positive and strongly log-concave since $\delta\Vert h''\Vert _ \infty\le\alpha+o(1)$ and $\delta\Vert h\Vert _ \infty=o(1)$. We have $q\sim\log n$ and $rq/\log q\to\infty$.

For fixed $j$ the scalar moment difference from the reference is bounded by $C_j\delta(1+q^{j/2}+\sqrt q)e^{-q/2}$ by Gaussian differentiation. The same estimate up to a fixed polynomial factor in $q$ holds for cumulant differences. In particular the squared Hilbert–Schmidt gap of each fixed-order joint cumulant, even **without** projection, is at most $C_j n\delta^2 e^{-q}\mathrm{poly} _ j(q)\to0$. This statement concerns cumulants. Replicated covariance factors can enlarge higher raw moment tensors.

## 2. The weak reading of every coordinate

In the noisy instrument $\sqrt r X+\sqrt{1-r}\thinspace G$, the scalar likelihood relative to the standard normal is

$$
1\pm \delta[e^{-q(1-r)/2}\sin(\sqrt{qr}\thinspace y)
  -\beta e^{-(1-r)/2}\sin(\sqrt r\thinspace y)].
$$

This follows by conditioning a Gaussian pair. The second summand is uniformly $o(n^{-1/2})$ since $\sqrt n\delta\beta=O(\sqrt q e^{-rq/2})$. The first has amplitude $\sqrt{2v/n}$ and variance asymptotic to $v/n$ under the reference. The scalar deviations are centered, independent and uniformly $O(n^{-1/2})$. Thus the sum converges under the reference to $Z\sim N(0,v)$ by the bounded triangular-array central limit theorem, and the sum of squares tends in mean square to $v$. The two log likelihoods converge jointly to $\pm Z-v/2$ by Taylor expansion. Their exponentials have bounded second moments by independence. The limiting experiment is a scalar observation distributed as $N(\pm\sqrt v,1)$, so optimal equal-prior accuracy tends to $\Phi(\sqrt v)$.

## 3. A statistic on the random subspace

Write $P$ for the orthogonal projection. Regard the observation as the lifted vector $Y=PX$. Use the observable

$$
S=\sqrt{2v/n}\sum _ {i=1}^n\sin(wY_i).
$$

Work on the event from [the block estimates, (10)](interpolation.md) with $b=1$, where $P _ {ii}=r+O(h_n)$ and $|P _ {ij}|=O(h_n)$ for $i\ne j$, $h_n=\sqrt{k\log n}/n$. In particular $q h_n\to0$.

Under the reference $X\sim N(0,I)$, the variance of $S$ tends to $v$. The diagonal variances tend uniformly to $1/2$ before scaling. Off the diagonal the covariance is

$$
e^{-q(P _ {ii}+P _ {jj})/2}\sinh(qP _ {ij}).
$$

For the linear part of the hyperbolic sine the absolute value of the **sum** divided by $n$ is $O(q e^{-qr+o(1)})$ using $\Vert P-\mathrm{diag}P\Vert \le2$. The remaining absolute sum divided by $n$ is $O(q^3 h_n k/n)=o(1)$ by $\sum P _ {ij}^2=k$. As a function of the ambient standard normal its gradient has norm $O(\sqrt q)$ and Hessian has operator norm $O(q/\sqrt n)$. Apply [Chatterjee, Theorem 2.2, Gaussian case](https://arxiv.org/pdf/0705.1224#page=7) to obtain convergence to $N(0,v)$.

We compare likelihoods for the family of product laws with one-coordinate density $1+t\delta h$ relative to the reference for $-1\le t\le1$.

For $X$ drawn under the reference, let $D_t(Y)$ be the marginal likelihood of the product with parameter $t$ and write $D_t=\sum _ {j=0}^n t^j U_j$ with $U_0=1$. The first derivative $U_1$ is the conditional expectation of $\delta\sum_i h(X_i)$ given $PX$. We will instead use an $L^2$ comparison with the exponential of $S$ through polynomials of fixed degree. The mixed moments in §4 provide the needed calculation.

## 4. Mixed moments for fixed powers of the score

For every fixed $m$ and either endpoint (or fixed $|t|\le1$),

$$
\mathbb E_t S^m\ \longrightarrow\ \mathbb E(Z+tv)^m . \tag{1}
$$

Here the expectation averages over frames as well. We prove this using the ambient likelihood expansion and random sign symmetry of the frame. Define $F_j(Y)=\sum _ {|I|=j}\prod _ {i\in I}\sin(wY_i)$ over distinct indices, and $R_j=j!(2v/n)^{j/2} F_j(Y)$. For $j=0$ put $R_0=1$. As $n$ grows, under the reference $R_j$ converges in distribution to the variance $v$ Hermite polynomial $H_j(Z;v)$ generated by $\exp(sZ-s^2v/2)$. Indeed

$$
\prod_i (1+s\sqrt{2v/n}\sin(wY_i))
$$

has linear log coefficient $S$, quadratic log coefficient tending to $-v/2$ and all higher fixed log coefficients tending to zero. For the quadratic term, the average of the sine squares has expectation tending to $1/2$ and variance $O(q/n)$ by the Gaussian Poincaré inequality applied to its gradient. This argument applies jointly at every fixed list of degrees.

Under the joint reference of frame and sample, sign changes $P\mapsto DPD,\ X\mapsto DX$ for diagonal signs $D$ preserve the law. They replace each $\sin(wY_i)$ by the corresponding signed value. Therefore distinct sets of indices are orthogonal, even across different sizes. Each $R_j$ has all fixed absolute moments uniformly bounded under this joint reference. Indeed in an even product of $2m$ distinct-index sums, each surviving label must occur at least twice, giving $O _ {j,m}(n^{jm})$ terms before the normalization $n^{-jm}$. Thus convergence holds also in moments. The good-frame argument of §3 and the polynomial identity above give **conditional weak convergence in probability** under the reference. Averaged moments suffice for the remainder of the proof.

For the likelihood coefficients,

$$
U_j=\delta^j\sum _ {|I|=j}\mathbb E_0\left[\prod _ {i\in I} h(X_i)\mid P,Y\right].
$$

The same sign symmetry makes $\mathbb E_0 U_j R_l=0$ for $j\ne l$. For equal orders only matching sets survive and

$$
\mathbb E_0 U_j R_j
=j!(2v/n)^{j/2}\delta^j\binom nj\thinspace
\mathbb E_0\prod _ {i=1}^j h(X_i)\sin(wY_i)
\longrightarrow v^j. \tag{2}
$$

Here and below the expectation includes the frame. To verify (2), first omit the $\beta$ terms. Conditional on $P$, expand the $2j$ sines into exponentials with signs $\varepsilon,\tau\in\lbrace -1,1\rbrace ^j$. Their Gaussian factor is

$$
\exp[-q(j+\tau^\top P _ {II}\tau+2\varepsilon^\top P _ {II}\tau)/2].
$$

On the good event this equals the same expression at $P _ {II}=r I$ times $1+O_j(q h_n)$ uniformly for all the terms. At $rI$ the answer is

$$
\left[\tfrac12 e^{-q(1-r)/2}(1-e^{-2qr})\right]^j.
$$

The absolute sum of terms is at most $e^{-jq(1-r)/2}$, so the relative error tends to zero. For each sine of frequency one chosen from a $\beta$ term, at $rI$ the absolute factors instead contribute at most $\beta e^{-(1+qr-2wr)/2}$, whose ratio to $e^{-q(1-r)/2}$ is $w e^{-qr+wr}=o(1)$. The perturbation error is again uniformly multiplicative. In this computation choose the good-frame probability $1-O_j(n^{-j-2})$ by increasing the constant in the entry bound (10), which follows by increasing its chi-square threshold. The bad frames then contribute negligibly even after the factor $O_j(n^{j/2})$. This proves (2) by $n\delta^2 e^{-q(1-r)}/2=v$.

## 5. A sharp mean-square upper bound

Use [the exact matrix integral, (4)](optimality.md) for the product with parameter $t$. Its scalar transform is

$$
F(z)=1+t\delta e^{-q/2}[\sin(wz)-w\sin z].
$$

The odd term has zero Gaussian expectation for every matrix $B$. Write $m(B)=\mathbb E|F((x+iy)/\sqrt2)|^2$ with $(x,y)\sim N(0,B)$ and $b=\Vert B\Vert _ {\rm op}$. At $B=rI$, circular symmetry and the Gaussian generating function give

$$
m(rI)=1+t^2\delta^2 e^{-q}\thinspace[\sinh(qr)-2w\sinh(wr)+q\sinh r]
=1+(t^2 v+o(1))/n .
$$

For $\Vert B-rI\Vert \le n^{-1/4}$ the same estimate holds uniformly. In fact $\mathbb E|\sin(wz)|^2=(e^{qB _ {22}}-e^{-qB _ {11}})/2$ by the real and imaginary parts of the sine. The $\sin z$ correction is negligible by Cauchy–Schwarz and $q e^{-qr}\to0$. The matrix beta law in (4) concentrates on this neighborhood, by the entropy bound in [§4](optimality.md) centered at $r _ {\ast}=(k-3)/(n-6)=r+O(1/n)$. Its normalizing integral divided by its maximum is at least $c(r/n)^{3/2}$ by integration on the local scale $\sqrt{r/n}$.

To control the weighted tail, $m(B)-1\le C\delta^2 e^{-q}(e^{qb}+q)$ throughout. For $b\ge1/2$ the right side is $O(q^{-2})$ while the beta weight relative to its maximum is $e^{-\Omega(n)}$ since $r\to0$. For $b<1/2$ the right side is $o(n^{-1/2})$, since $e^{-q/2}=q\sqrt{2v/n}\thinspace e^{-qr/2}/\alpha$. Outside the neighborhood the same relative beta weight is at most $e^{-\Omega(\sqrt n)}$. The numerator tail is therefore negligible after normalization. We have proved

$$
\mathbb E_0 D_t^2\to e^{t^2v}. \tag{3}
$$

## 6. Completion in the joint experiment and for typical frames

By (2), (3) and the $R_j$ reference moments, for any fixed $J$,

$$
\lim_n\mathbb E_0\left|D_t-\sum _ {j=0}^J t^jR_j/j!\right|^2
=e^{t^2v}-\sum _ {j=0}^J(t^2 v)^j/j!.
$$

Let $J\to\infty$. The polynomial likewise converges in limiting Gaussian $L^2$ to $e^{tZ-t^2v/2}$ by the Hermite generating function. For any fixed finite list of $t$ the conditional joint likelihood laws under the reference converge weakly in probability to these exponentials. To justify this last passage, the conditional error for bounded Lipschitz tests is bounded by the conditional mean absolute error, which is small in probability by Markov and the displayed estimate as $J\to\infty$. For conditional expectations of functions of at most linear growth, truncate using (3) and Markov again. This includes the absolute difference of the endpoint likelihoods, hence the conditional optimal accuracy. It also gives (1) in the averaged experiment by the uniform reference moments and Cauchy–Schwarz. No unbounded exponential of the finite score is used.

Both experiments therefore have limiting accuracy **$\Phi(\sqrt v)$**, even though all fixed-order cumulant gaps vanish. For $v=1$ this is $0.841344746\ldots$. This example concerns $k=n^{1-o(1)}$ with $k/n\to0$. It leaves [06](06-instruments.md) open for general pairs. The evenness of the Gaussian reference and oddness of the perturbation are crucial to the orthogonal expansion used here.
