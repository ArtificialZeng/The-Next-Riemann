# Exact random sections of products · the fixed-cloud case of 07

**Proof draft, 18 December 2026.** This note addresses the two [cube tests](cube.md) and one more general consequence of [07](07-sections.md). The argument below is proposed for review. No priority or independent verification is claimed.

## Statement

Take finitely many types of blocks. A block of type $a$ has fixed dimension $d_a$, a bounded support, and a fixed full-dimensional isotropic log-concave density $\mu_a$. Form $X$ as the product of independent blocks of these types in $\mathbb R^n$. Dependence within each block is unrestricted subject to these conditions. Write $N _ {a,n}$ for the number of blocks of type $a$. Assume $N _ {a,n}d_a/n\to p_a>0$ and $\sum_a p_a=1$. All norms below are Euclidean. Fix $t\ge0$, $k/n\to\alpha\in(0,1)$.

Reveal a Haar frame of $k$ rows, its exact readings on $X$, and the optional side channel $Y_t=\sqrt t X+G$ with independent standard Gaussian noise. Let $D_n$ be the trace of the conditional covariance divided by $n$, **at the realized data**. Put

$$
m_a(u)=\frac{1}{d_a}\mathbb E\mathrm{tr}\mathrm{Cov}(X_a\mid\sqrt u X_a+G_a),
\qquad m(u)=\sum_a p_a m_a(u).
$$

There is a unique $\gamma>t$ with $(\gamma-t)m(\gamma)=\alpha$. The proposed conclusions are

1. $D_n\to m(\gamma)$ in probability. Each type's average posterior variance per coordinate tends to $m_a(\gamma)$ in probability.
2. For every fixed $l$, the joint law of $l$ posterior samples on any fixed finite list of blocks converges weakly, after averaging the data, to the independent Gaussian-denoising **block experiments** at precision $\gamma$. Each experiment uses one shared observation for all its $l$ samples.
3. With the calibration of 07, $W_2^2/(nl)\to0$ for the two whole clouds for every fixed $l$. For the cube and $t=0$, both limiting quantities in the [interval calculation](cube.md) therefore have the predicted values, conditional on this proof being correct.

The argument uses a nearby number of exact rows to control the covariance. An information ordering then gives the conclusion at the prescribed number of rows, including a transfer for nonlinear statistics.

## 1. A direction that forces a detectable variance drop

Use independent Gaussian rows with entries $N(0,1/n)$. Their span is Haar, and given the matrix the readings are equivalent to exact orthogonal projection onto the row space. The extra choice of the basis within the row space conveys no information about $X$. The same observation applies to any deleted collection of columns.

Consider either the full product or the product left after deleting a fixed list of blocks. In both cases keep $n$ as the normalization and always include the side channel on the coordinates retained. Denote by $C_j$ the random posterior covariance after $j$ rows, and let $h(j)=\mathbb E\mathrm{tr} C_j/n$. These quantities refer to the corresponding product. There is a common constant $K$ with squared norms at most $Kn$ on every product support, so $0\le h\le K$ and $\mathrm{tr} C_j\le Kn$ deterministically.

Given the data so far, the next Gaussian row $z$ reduces the expected trace by at least $z^\top C_j^2 z/(z^\top C_j z)$, by the best linear update, taking zero for a zero denominator. Write $C=C_j$. Gaussian quadratic moments and Cauchy–Schwarz give

$$
\mathbb E_z\frac{z^\top C^2z}{z^\top Cz}
\ \ge\ \frac{(\mathrm{tr}C^2)^2}
{\mathrm{tr}C^2\mathrm{tr}C+2\mathrm{tr}C^3}
\ \ge\ \frac{\mathrm{tr}C^2}{3Kn}.
$$

In particular

$$
\mathbb E\mathrm{tr}C_j^2/n^2\le 3K\big(h(j)-h(j+1)\big). \tag{1}
$$

Fix a finite list of deletion patterns, including one block and two blocks of each type, and the empty pattern. The list may also include any finite selection needed for conclusion 2. Let $b$ bound the total deleted dimension in any pattern. Choose a row count $j$ in a window of $\lfloor\sqrt n\rfloor$ consecutive integers adjacent to $k$. One can choose such a $j$ so that for **every** pattern

$$
h(j-b)-h(j+1)=O(n^{-1/2}). \tag{2}
$$

Indeed $h$ is nonincreasing and summing the differences over the window costs at most $(b+1)K$ per pattern. Choose a common minimizer of their sum. This works on either side of $k$. No simultaneous estimate over all sets of columns is needed, since the model is invariant under permutations of blocks of equal type. We first work at this $j$.

## 2. The remaining product looks Gaussian in a few fresh readings

For a pattern of total dimension $d\le b$, condition on the remaining product's side channel and $j-d$ fresh exact readings. Let $Z$ be that product centered at its conditional mean, $C$ its conditional covariance and $D=\mathrm{tr}C/n$. Two conditional copies are denoted $Z,Z'$.

The conditional law is log-concave on its affine support, by restriction of the original density and multiplication by a Gaussian likelihood. We use [Klartag, Theorem 1.2 and (1.4)](https://arxiv.org/pdf/2303.14938#page=3) after whitening on that support. Its Poincaré constant is at most $C_0\log(2n)\Vert C\Vert _ {\rm op}$. Applying this to squared norm and using (1)–(2) gives

$$
\mathbb E(\Vert Z\Vert ^2/n-D)^2
\le 4C_0 K\log(2n)\thinspace\mathbb E\Vert C\Vert _ {\rm op}/n
= O(\log(2n)n^{-1/4}).
$$

Here $\Vert C\Vert _ {\rm op}\le\sqrt{\mathrm{tr}C^2}$. Also $\mathbb E\langle Z,Z'\rangle^2/n^2=O(n^{-1/2})$ by conditional independence. Both facts hold for the other row counts in (1) covered by (2).

For fixed $\eta>0$ let $B$ be an independent $d$-row Gaussian matrix with entry variance $1/n$. On $D\ge\eta$ the law of $BZ$ conditional on the past and $B$ approaches $N(0,D I_d)$ in mean total variation, with the indicator of this event included in the expectation. To see this, use the characteristic function $\chi_B(s)$ of the conditional $BZ/\sqrt D$. Averaging over $B$ gives the conditional means

$$
\mathbb E_B\chi_B(s)=\mathbb E_Z e^{-|s|^2\Vert Z\Vert ^2/(2nD)},\quad
\mathbb E_B|\chi_B(s)|^2=\mathbb E _ {Z,Z'} e^{-|s|^2\Vert Z-Z'\Vert ^2/(2nD)} .
$$

On the indicated event these formulas give convergence in mean square to the standard Gaussian characteristic function for each fixed $s$. For clarity, extend the random law to the standard Gaussian on the complementary event. Every subsequence has a further subsequence with almost sure convergence on rational frequencies, and with uniformly bounded second moment almost surely. Indeed $\mathrm{tr}(BCB^\top)/D$ has conditional mean $d$ and variance $2d\mathrm{tr}C^2/(nD)^2$ on the event. Tightness and continuity thus identify the weak limit. The projected densities exist almost surely for large $n$ and are log-concave by [Prékopa's theorem](https://arxiv.org/pdf/1404.5886#page=13). By [Schuhmacher, Hüsler and Dümbgen, Theorem 2.1(ii)](https://arxiv.org/pdf/0907.0250#page=4) with zero weight, weak convergence to this full-dimensional Gaussian gives convergence in total variation. Boundedness and the subsequence criterion give the asserted mean convergence.

### Excluding loss of all residual variance

For any product above of ambient dimension $N=n-O(1)$, choose orthonormal coordinates along and perpendicular to the row space, denoting them by $U,V$. The expectation of the conditional differential entropy of $V$ given $U$, the frame and the side channel is bounded below by $-C_1 n$. Indeed the input entropy is a sum of fixed finite block entropies. The entropy of $U$ conditional on the frame is at most $\dim(U)\log(2\pi e)/2$ by isotropy. The further information revealed by $Y_t$ is at most $N\log(1+t)/2$ by the Gaussian maximum entropy bound and conditioning. Bounded full-dimensional log-concave densities on compact supports and their fixed-frame orthogonal marginals have finite entropy. The chain rule can also be applied first for each fixed frame.

With $q=N-\dim(U)$, the conditional entropy at a realized observation is at most $(q/2)\log(2\pi e\thinspace nD/q)$ by the trace bound for Gaussian entropy. Since $q/n\to1-\alpha>0$ and $D\le K$, we obtain $\sup_n\mathbb E(\log D) _ -<\infty$ for sufficiently large $n$. In particular $\Pr(D<\eta)$ tends to zero uniformly as $\eta\downarrow0$. The same argument works for the full trace at $j$ rows. This step prevents an extraneous zero solution to the fixed-point equation.

## 3. Reinsert the selected blocks

Call the selected vector $T$ of dimension $d$ and the remaining vector $X_R$. Rotate the $j$ readings by an orthogonal transformation depending only on the $j\times d$ selected columns. Their bottom $j-d$ rows become zero and their top square block becomes the positive square root $L$ of their Gram matrix. Almost surely the selected columns are independent. We have $L\to\sqrt\alpha I_d$ in probability by the law of large numbers.

Conditional on the selected columns, the rotated matrix on $X_R$ is still independent Gaussian, including independence between its two row groups. First reveal the whole matrix, both side channels and just the bottom $j-d$ exact readings. Call this information $\mathcal C$. Given $\mathcal C$, the selected and remaining vectors are independent. The final $d$ readings, after subtracting their background means, are

$$
L T+B Z ,
$$

with $Z,D$ as in §2. The full data are denoted by $\mathcal F$. For comparison also let $\mathcal R$ reveal $T$ in addition to $\mathcal F$. At $\mathcal R$ the remaining vector has received exactly $j$ Gaussian rows. In this paragraph let $h_R$ refer to the remaining product.

For posterior means $M _ {\mathcal H}=\mathbb E[X\mid\mathcal H]$ the nesting and orthogonal projection identity give

$$
\mathbb E\Vert M _ {\mathcal F}-M _ {\mathcal C}\Vert ^2/n
\le h_R(j-d)-h_R(j)+O(1/n)=o(1).
$$

The $O(1/n)$ covers the bounded selected vector. This **expected** estimate also gives a comparison between the **realized** traces. Given $\mathcal C$, the variable $\Vert X-M _ {\mathcal C}\Vert ^2/n$ differs from $D$ by $o(1)$ in mean absolute value by §2 and boundedness of $T$. Take its conditional expectation given $\mathcal F$ and subtract $\Vert M _ {\mathcal F}-M _ {\mathcal C}\Vert ^2/n$. Thus for the full normalized posterior trace $D_F$,

$$
\mathbb E|D_F-D|=o(1). \tag{3}
$$

This holds for each fixed deletion pattern, with the same full random variable $D_F$ in every comparison. Only the coarse trace $D$ changes with the deletion pattern.

## 4. A random scale identifies itself

Given the coarse data one may replace $BZ$ by independent Gaussian noise of covariance $D I_d$ at mean total variation cost $o(1)$ by §2. On $D\ge\eta$ one can then replace $L$ by $\sqrt\alpha I_d$ at cost $o(1)$ by boundedness of $T$ and Gaussian translation. Finally let $\eta\downarrow0$. These replacements transfer the joint law of the coarse data, selected vector and last readings, hence also the joint law of the data and any fixed $l$ conditional samples of the selected vector. Indeed for two joint laws at distance $\delta$ the first data law averages the conditional TV distances to at most $2\delta$ by inserting the second conditional kernel with the first marginal. Tensorization then gives a bound $(1+2l)\delta$.

The background scale $D$ is independent of $T$ and its side channel. In the comparison experiment combining the last observations with the side channel gives a Gaussian observation of precision $t+\alpha/D$ on each selected coordinate. Conditional on $D$, this gives independent posterior experiments across selected blocks. For a bounded continuous test $f$ of the selected block samples let $F_f(x)$ be its expectation in that experiment with $D=x$. It is continuous for $x>0$ by continuity of the Gaussian kernel in total variation. For every bounded continuous $w$ on $[0,K]$, transferring $D$ to $D_F$ using (3) and the lower-tail estimate gives

$$
\mathbb E[w(D_F)f]=\mathbb E[w(D_F)F_f(D_F)]+o(1). \tag{4}
$$

The transfer is made in the original experiment before discarding data, and on the resulting expectation over the coarse scale. It requires no formula for a posterior trace in the artificial experiment.

For one block take $f$ to be half the squared difference between its two posterior samples divided by the block dimension. Its expectation conditional on full data is that block's normalized trace. Sum (4) with the deterministic type proportions, using exchangeability within types. With $H(x)=m(t+\alpha/x)$ this gives

$$
\mathbb E[w(D_F)(D_F-H(D_F))]=o(1).
$$

The function $H$ extends continuously to zero with value zero by the linear estimation bound $m(u)\le1/(1+u)$. Taking $w(x)=x-H(x)$ forces every subsequential limit to satisfy $D_F=H(D_F)$ almost surely. The log bound excludes an atom at zero. The positive root is unique by §5. Thus $D_F\to m(\gamma)$ in probability. Applying (4) to one and two distinct blocks of a type gives the type-specific means and vanishing variances of the type averages. The same equation gives conclusion 2 at the selected row counts.

## 5. Uniqueness of the crossing

For a fixed compact block with posterior covariance $C_u$ at Gaussian precision $u$, write $m_a(u)=\mathbb E\mathrm{tr} C_u/d_a$. Then

$$
m_a'(u)=-\mathbb E\mathrm{tr} C_u^2/d_a.
$$

One verification uses $b=\sqrt u$, the output density $p$, the posterior mean $a(y)$ and second moment $Q(y)$. Differentiation gives $\partial_b p=-\mathrm{div}(pa)$, $\partial_b(pa)=-\mathrm{div}(pQ)$ (row-wise divergence) and $\nabla a=b C_u$. Differentiating $\int p|a|^2$ and integrating by parts gives $2b\int p\mathrm{tr} C_u^2$. Bounded support justifies each operation by Gaussian tails.

At a fixed output the posterior is $u$-strongly log-concave. The Poincaré inequality [in (1.7) here](https://arxiv.org/pdf/2303.14938#page=4) gives $C_u\preceq I/u$. Equality in any unit direction would imply equality for the centered linear function $L$ in that direction. Applying the inequality to $L+\epsilon f$ with both signs of $\epsilon$ forces $\mathbb E[L f]=\mathbb E[\partial_L f]/u$ under this posterior, where the derivative is along the chosen unit vector. For $f=e^{sL}$ this forces a Gaussian moment generating function, impossible on a compact support. Hence all eigenvalues are strictly below $1/u$ and strictly positive. This proves $(u-t)m_a(u)$ strictly increasing for $u>t$. The high-precision limit is one by the fixed-dimensional [density argument](07-sections.md). The finite mixtures and their limits inherit these facts. In particular the calibrations $\gamma_n$ of 07 converge to $\gamma$ by bracketing the unique root.

## 6. Return to the requested count and to the whole cloud

Choose counts $j _ -\le k\le j _ +$ as in §1 on opposite sides of $k$, and couple by revealing the first rows of a single random matrix. Write $\mathcal F_s$ for the data up to row $s$. For any bounded continuous function $f$ of one prescribed finite list of blocks, the conditional expectations $\mathbb E[f\mid\mathcal F_s]$ form a martingale. The expected squares at $j _ -,j _ +$ have the same limit by conclusion 2 there applied to two posterior samples and the product test $f\otimes f$. Therefore the two martingale values differ by $o(1)$ in $L^2$, and the same is true between $k$ and either endpoint. Products of any fixed number of these conditional expectations transfer by boundedness. Finite sums of such product functions are uniformly dense on the compact product of sample supports. This proves conclusion 2 at $k$, including nonlinear tests. Taking one and two blocks again proves conclusion 1 there.

For each type form the empirical measure of its ordered $l$-tuples of block samples. Its integral against a continuous function has the prescribed limiting mean and vanishing variance by the one- and two-block conclusions. Since the type's sample space is fixed and compact, a countable dense set of tests gives weak convergence in probability, hence convergence in expected squared Wasserstein distance to the deterministic target. The same holds in the actual Gaussian experiment by independence across blocks and $\gamma_n\to\gamma$.

Sample the two empirical measures jointly across types using their respective laws, then match each pair of type lists by a least-cost permutation, which realizes squared Wasserstein cost for equal masses. Randomly relabel the matched pairs within each type with independent uniform permutations. Both cloud marginals are correct by invariance under all within-type relabelings. The expected cost per block tends to zero by the triangle inequality through the limiting measure. Summing over the finitely many types proves conclusion 3.

## Scope and points to challenge

The number of blocks grows, but the number of types, each block dimension and the cloud size stay fixed. The permutation argument uses this distinction. It gives no result at $l=\lfloor n^{2/3}\rfloor$. The proof also uses independence of the selected and remaining inputs before adding the top readings. A global log-concave interaction can remove that independence. The hardest checks are (3), the use of (4) with the same realized trace across deletion patterns, and the two-sample martingale transfer.

The closest comparisons in the [research notes](context.md) include [Sáenz and Sur, §2.1](https://arxiv.org/pdf/2601.00091#page=5) for deletion methods in generalized linear models and [Reeves and Pfister, Theorem 1](https://arxiv.org/pdf/1607.02524#page=2) for compressed sensing with noisy Gaussian measurements. The argument here directly conditions on exact readings and uses fixed-dimensional log-concave projections. A literature audit for equivalent noiseless statements is still needed.
