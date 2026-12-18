# A sharp boundary for the hidden-section proposal

Proof drafts for [07](07-sections.md). Two calculations locate the proposed threshold. The first works for every rotationally invariant isotropic log-concave law and every $l=o(n)$. The second gives a quantitative obstruction for Gaussian input when $l$ is comparable to $n$ or larger. Neither argument uses proposal 05 or 06.

## 1. A radial input

For such $X$ we have $\Vert X\Vert ^2/n\to1$ in $L^1$. Here is a short verification. The radial density is proportional to $s^{n-1}e^{-V(s)}$ for convex $V$, possibly infinite off its support. Compare it to the gamma density of shape $n$ and the same mean. The log density ratio is concave, so the interval on which the first density exceeds the second is connected. Unless the densities agree, mass and mean equality force two sign changes, say at $a,b$. Multiply their difference by $(s-a)(s-b)$ and integrate. The result is nonpositive, so the radial second moment is no greater than the gamma second moment. Thus $\mathrm{Var}\Vert X\Vert \le(\mathbb E\Vert X\Vert )^2/n\le1$. Isotropy and Cauchy–Schwarz give the assertion.

Let $P=A^\top A$, $H=I-P$, and $Q=H(\sqrt t X+G)$. Set

$$
b=PX+\frac{\sqrt t}{1+t}Q,\qquad e=Q/\Vert Q\Vert ,\qquad c=\frac{1-\alpha}{1+t}.
$$

These objects are determined by the section data. We keep the independent noise vector at $t=0$. The event $Q=0$ has probability zero. The following argument also allows $P=0$ identically and $t=t_n$ tending to any finite nonnegative number, using $\alpha=0$ and the limiting $t$ in the expression for $c$.

Each posterior draw $X_i$ has, jointly with the data, the same law as $X$ with the data. Decompose

$$
X_i=b+\delta_i+\xi_i,\qquad
\delta_i=\left(\langle X_i,e\rangle-\frac{\sqrt t}{1+t}\Vert Q\Vert \right)e,\quad
\xi_i\in\mathrm{range}(H)\cap e^\perp.
$$

Then

$$
\Vert b\Vert ^2/n\to1-c,\qquad
\mathbb E\Vert \delta_i\Vert ^2/n\to0,\qquad
\Vert \xi_i\Vert ^2/n\to c
\tag{1}
$$

where the two random limits are in $L^1$. Indeed the squared fractions of $X$ in the two spaces tend to $\alpha,1-\alpha$ by radial concentration and the ratio of independent chi-squares for a uniform direction. Also $\Vert HG\Vert ^2/n\to1-\alpha$ and $\langle HX,HG\rangle/n\to0$ in $L^1$ by conditioning. Hence $\Vert Q\Vert ^2/n\to(1+t)(1-\alpha)$ and $\langle X_i,Q\rangle/n\to\sqrt t(1-\alpha)$. Division gives $\Vert \delta_i\Vert ^2/n\to0$ in probability. Its bound by $2(\Vert X_i\Vert ^2+\Vert Q\Vert ^2)/n$ is uniformly integrable by the preceding $L^1$ limits. Orthogonal decomposition now gives (1).

Conditionally on the data, the $\xi_i$ have independent uniform directions in the indicated space of dimension $d=n-k-1$, even upon fixing their lengths and the parallel coordinates. This follows by rotational invariance of the prior and the Gaussian likelihood on the section. At zero length an auxiliary independent direction may be used.

In particular for $P=0$ and fixed or convergent finite $u=t_n$, we have

$$
m_n(u)=\frac1{2n}\mathbb E\Vert X_1-X_2\Vert ^2=\frac1{1+u}+o(1)
$$

by (1) and independence of the perpendicular directions. The sequential assertion implies uniform convergence on each compact interval by subsequence extraction. Thus $\gamma_n\to(\alpha+t)/(1-\alpha)$ in 07. Indeed the limiting crossing function $(u-t)/(1+u)$ is strictly increasing and a finite upper bracket exists. The denoising cloud has exactly the same limiting pair $1-c,c$ in (1).

### Coupling all points

In either model first replace $b$ by a vector of length $\sqrt{n(1-c)}$ in its own direction, discard $\delta_i$, and replace each $\xi_i$ by $\sqrt{nc}$ times its unit direction. By $(\sqrt x-\sqrt y)^2\le|x-y|$ and (1) the total expected squared cost is $o(nl)$, with no union bound over points. In the two applications $1-c>0$, and $b\ne0$ almost surely for sufficiently large $n$.

Let $\Theta$ contain the $l$ unit directions as columns and $U=\Theta(\Theta^\top\Theta)^{-1/2}$ be their polar frame. It exists almost surely eventually since $l=o(n)$. Then

$$
\mathbb E\Vert \Theta-U\Vert _ {\rm F}^2
\le\mathbb E\Vert \Theta^\top\Theta-I_l\Vert _ {\rm F}^2
=\frac{l(l-1)}{d}.
$$

The inequality follows by comparing each singular value with one. Each distinct pair has expected squared inner product $1/d$. This second replacement costs at most $n c\thinspace l(l-1)/d=o(nl)$.

After averaging over the data, $(b/\Vert b\Vert ,U)$ is an orthonormal $(l+1)$-frame whose law is invariant under all left orthogonal transformations, hence Haar in both models. The resulting clouds have the **same** law. The triangle inequality proves $W_2^2/(nl)\to0$. The averaging step is essential. For a fixed revealed section its normal space could be used in a test.

## 2. Gaussian obstruction at linear size, with an explicit bound

Take $\mu_n=N(0,I_n)$. Put $D=n-k$, $m=l-1$, $c_n=D/[n(1+t)]$. The calibrated denoising posterior has covariance $c_n I_n$. The section posterior has covariance $H/(1+t)$. Subtract the common mean of a cloud by right multiplying its $n\times l$ matrix by any $l\times m$ isometry onto $\mathbf 1^\perp$. Call the two resulting matrices $Z,Z'$ respectively for section and denoising. This operation contracts Frobenius distance.

Their normalized Grams $B=Z^\top Z/n$ and $B'={Z'}^\top Z'/n$ have marginal laws $c_n W_D$ and $c_n W_n$, where $W_d=J^\top J/d$ for a $d\times m$ standard Gaussian matrix $J$. This uses independence of observations and posterior innovations in the Gaussian model conditional on the frame. No independence between $Z$ and $Z'$ is required in a coupling.

The exact second and third moments are

$$
\frac{\mathbb E\mathrm{tr}W_d^2}{m}=1+\frac{m+1}{d},\qquad
\frac{\mathbb E\mathrm{tr}W_d^3}{m}=
1+\frac{3(m+1)}d+\frac{m^2+3m+4}{d^2}=:K(d,m).
$$

For the second moment, identical and distinct columns contribute $d(d+2)$ and $d$ before scaling. For the third, products of three cyclic inner products have means $d(d+2)(d+4)$, $d(d+2)$ and $d$ when the column indices take one, two and three distinct values. This follows by conditioning on individual Gaussian columns. Per first index their multiplicities are $1,3(m-1),(m-1)(m-2)$.

Consider $F(Z)=\mathrm{tr}B^2/m$, a convex function since

$$
\mathrm{tr}B^2=\sup _ {T\succeq0}\left\lbrace 2\mathrm{tr}(TB)-\mathrm{tr}T^2\right\rbrace .
$$

Each expression inside the supremum is convex in $Z$, and equality holds at $T=B$. Its gradient is $4ZB/(mn)$. For any coupling, the tangent inequality at $Z$ gives

$$
c_n^2(m+1)(1/D-1/n)=\mathbb E[F(Z)-F(Z')]
\le\left(\frac{16c_n^3K(D,m)}{mn}\thinspace\mathbb E\Vert Z-Z'\Vert _ {\rm F}^2\right)^{1/2}.
$$

Therefore

$$
\boxed{\quad
\frac{W_2^2}{nl}\ \ge\
\frac{m}{l}\frac{c_n}{16 K(D,m)}
\left(\frac{(m+1)k}{Dn}\right)^2 .\quad}
$$

For $l/n\to\beta\in(0,\infty]$ this lower bound tends to

$$
\frac{1-\alpha}{16(1+t)}
\cdot \frac{\alpha^2\beta^2}{(1-\alpha)^2+3(1-\alpha)\beta+\beta^2},
$$

using the continuous limit at infinity. It is strictly positive. Any sequence with $l\ne o(n)$ in the sense that $l/n$ fails to tend to zero has such a subsequence. At $t=0,\alpha=1/2,\beta=1$ the bound is $1/352$. This proves necessity for the universal claim, even when affine rank alone cannot certify the distinction at small positive $\beta$.

The cost lower bound concerns the transport of whole clouds. It does not describe an optimal error probability or the smallest sample size for an unrestricted statistical test.
