# One direction of 05 · a decision rule at every fixed order

**Proof draft.** The argument below is self-contained given a dimension-free Poincaré bound on both input laws, the elementary Haar invariance of a Gaussian row space and the fixed-order Gaussian chaos central limit theorem specified below. It does not give the conjectured upper bound. Independent checking is needed.

## 1. Result and inputs

Take the moment matching, isotropy, tensor $T=T_n$ and scaling of [05](05-decision.md), with $c,\rho>0$. It is enough here to assume all moments exist and both laws satisfy

$$
\mathrm{Var}(f)\le C\thinspace\mathbb E|\nabla f|^2
$$

for all polynomials, with a common $C$ independent of $n$. For isotropic log-concave laws we invoke the Poincaré bound stated in [Bizeul, Klartag and Lehec, Theorem 1.1](https://arxiv.org/pdf/2610.05474#page=2). The conditional argument given here can be assessed separately from that recent preprint. Independent-coordinate exponential, uniform and Gaussian examples admit the same input directly via one-dimensional Poincaré bounds and tensorization.

Write $\theta^2=c^d\rho/d!$. We construct a statistic $S$ from a $k\times n$ matrix of independent standard normal rows and the $k$ linear measurements. For a typical fixed such matrix, under each law respectively,

$$
S\Rightarrow N(0,\theta^2),\qquad S\Rightarrow N(\theta^2,\theta^2)
$$

in the sense of weak convergence in probability over the matrix. The rule $S>\theta^2/2$ for $\nu$ thus achieves the proposed accuracy. The row space is Haar by invariance, and the measurements recover, and are recovered from, projection onto it when the instrument is known. The optimal success depends only on that space. Consequently for every $\varepsilon>0$,

$$
\Pr_E\lbrace P_n^{\ast}(E)<\Phi(\theta/2)-\varepsilon\rbrace \longrightarrow0 . \tag{A}
$$

A basis of a given space can also be selected with auxiliary randomness using the conditional Gaussian matrix law. No optimization over possibly unknown orientations of the laws enters. If $c\rho=0$ the lower bound is trivial.

## 2. A tensor estimate from Poincaré

Write $W_m^\lambda(x)$ for the symmetric Appell tensor generated, as a formal series, by

$$
\frac{\exp(t\cdot x)}{\mathbb E _ \lambda\exp(t\cdot X)}
=\sum _ {m\ge0}\frac1{m!}\langle W_m^\lambda(x),t^{\otimes m}\rangle .
$$

Use only the finitely many coefficients required in a calculation. Thus $W_0=1$, $\mathbb E _ \lambda W_m^\lambda=0$ for $m>0$, and differentiating in $x$ lowers order with factor $m$. The two laws give identical tensors through $d-1$, and $W_d^\mu=W_d^\nu+T$. For every deterministic tensor $A$, iterating Poincaré gives

$$
\mathbb E _ \lambda|\langle A,W_m^\lambda\rangle|^2
\le C^m(m!)^2\Vert A\Vert ^2 \quad (m>0). \tag{B}
$$

Indeed symmetrize $A$ at no cost and apply Poincaré to each coordinate of each derivative, which is centered until the last derivative. The same estimate holds when some output slots are left free and the result is summed in squared norm.

Every flattening of the order $m$ cumulant tensor across two nonempty sets of slots has operator norm $O _ {m,C}(1)$. To see this, take the expectation of two Appell generating functions with variables $s,t$. This gives

$$
\exp\big(\Lambda(s+t)-\Lambda(s)-\Lambda(t)\big),\qquad
\Lambda(t)=\log\mathbb E e^{t\cdot X}.
$$

The coefficient with $p$ slots on the left and $m-p$ on the right is a sum over set partitions in which every block meets both sides, with a cumulant for each block. The full coefficient, interpreted by mixed differentiation at zero, is the cross second moment of the two Appell tensors, bounded in operator norm by (B) and Cauchy–Schwarz. The one-block term is the desired flattening. Every other partition is a tensor product of lower-order flattenings up to permutations of the slots on each side. Their operator norms multiply. Induction from $m=2$ proves the assertion. In particular

$$
\Vert T\Vert _ {\rm op,split}=O _ {d,C}(1)\ \text{for every split},\qquad
\Vert T\Vert ^2=O _ {d,C}(n). \tag{C}
$$

The second assertion uses the one-slot split. The all-split estimate is used below. The fixed-order one-slot estimate also follows from [Bizeul, Klartag and Lehec, Theorem 1.2](https://arxiv.org/pdf/2610.05474#page=4).

The same input gives $|X|^2/n\to1$ in probability by applying Poincaré to $|X|^2$. For independent draws $X,X'$ we have $\mathbb E(X\cdot X')^2=n$ by isotropy. Their normalized directions therefore become orthogonal in probability. Events where either norm vanishes may be omitted with probability tending to zero.

## 3. The observable polynomial

Let $G_i$ be independent standard Gaussian row vectors, written as columns when convenient, and $Y_i=G_i\cdot X/\sqrt n$ the observations. Put $Z_i=Y_i G_i/\sqrt n$. Let $\mathcal W_d^\mu(v_1,\ldots,v_d)$ be the symmetric, separately affine tensor polarization of $W_d^\mu$, equal to $W_d^\mu(x)$ on $(x,\ldots,x)$. Explicitly replace $x^{\otimes m}$ in each coefficient by the average of the symmetrized products of $m$ *different* arguments among the $d$. This defines

$$
\boxed{\displaystyle
 S=\frac1{n^d}\sum _ {|I|=d}\left\langle T,\mathcal W_d^\mu((nZ_i) _ {i\in I})\right\rangle .} \tag{D}
$$

The set sum is unordered. This is a polynomial of degree at most $d$ in the observed coordinates for fixed matrix. It can be evaluated without the original $X$.

Conditional on $X$, put $A_i=Z_i-X/n$. They are independent and centered. Expanding each term of (D) around its common argument $X$ gives exactly

$$
S=\sum _ {j=0}^d\binom{k-j}{d-j}n^{-(d-j)}
     \sum _ {|J|=j} T\big((A_i) _ {i\in J},W _ {d-j}^\mu(X)\big). \tag{E}
$$

The notation contracts all slots. The mixed derivative in $j$ distinct arguments on the diagonal is the $j$-th derivative of $W_d^\mu$ divided by $d(d-1)\cdots(d-j+1)$, hence the displayed coefficient. Each fixed $J$ occurs in precisely $\binom{k-j}{d-j}$ supersets.

The $j=0$ term has expectation zero under $\mu$ and $\binom{k}{d}n^{-d}\Vert T\Vert ^2\to\theta^2$ under $\nu$. Its variance is $O((k/n)^{2d}n)=o(1)$ by (B). For $1\le j<d$, the terms indexed by distinct subsets are conditionally orthogonal. One has

$$
\mathbb E[A_iA_i^\top\mid X]=(|X|^2 I+XX^\top)/n^2.
$$

On $|X|^2\le 2n$ this matrix is bounded by $4I/n$. Apply (B) to the remaining tensor slots after taking conditional second moments. The expectation of the squared $j$-th sum including its prefactor and the event indicator is bounded by

$$
O _ {d,C}\big((k/n)^{2(d-j)}(k/n)^j\Vert T\Vert ^2\big)
=O _ {d,C,c}(n^{-1+j/d})=o(1).
$$

The excluded event has probability tending to zero. These terms are thus negligible in probability under the joint law. The top term remains.

## 4. Keeping the instrument fixed

To prove conditional convergence it suffices to show that the top sums for two independent samples $X_1,X_2$ seen through the **same** matrix converge jointly to independent copies of $N(0,\theta^2)$. Indeed, for any bounded continuous test function, the first moment of the conditional expectation is given by one sample and the second moment by those two samples. This gives convergence in mean square to the desired integral. A countable convergence-determining family then yields weak convergence in probability. The argument can be applied under either law. The small errors already controlled in joint probability pass to the pair by a union bound.

Condition on the samples. Write $e_a=X_a/|X_a|$, $a=1,2$, and let $P$ project onto their span. Decompose independent Gaussian rows as $G_i=P G_i+(I-P)H_i$, where $H_i$ are fresh full standard Gaussian vectors independent of $P G_i$. With $g _ {ia}=e_a\cdot G_i$, the top term for sample $a$ uses

$$
A _ {ia}=(|X_a|/n)\big[g _ {ia}(I-P)H_i+(g _ {ia}P G_i-e_a)\big].
$$

Replace the bracket by $g _ {ia} H_i$. This changes the top sum by $o _ {\mathbb P}(1)$. In fact both the removed and the added span parts are centered per row and supported on a space of dimension at most two. Their covariance operators are bounded by an absolute constant. Expand the difference of the multilinear contractions, one row at a time. Each term has at least one slot projected onto that span and thus squared tensor norm $O _ {d,C}(1)$ by (C). Other slot projections or identity operators do not increase the norm. Distinct subsets remain conditionally orthogonal. The total conditional squared error on $|X_a|^2\le2n$ is $O _ {d,C}((k/n)^d)=o(1)$. This construction preserves the common Gaussian vectors $H_i$ for the two samples.

Now condition also on the scalar weights $g _ {ia}$. Put $Q_a=\sum_i g _ {ia}^2$ and $U_a=\sum_i g _ {ia}H_i/\sqrt{Q_a}$. The $U_a$ are standard Gaussian vectors with cross covariance $r I$, where $r=\sum_i g _ {i1}g _ {i2}/\sqrt{Q_1Q_2}$. We have $Q_a/k\to1$ and $r\to0$ in probability by the conditional Gaussian second and fourth moments and the asymptotic orthogonality just proved.

Let $\mathcal H_d$ be the Appell tensor for a standard Gaussian. The replacement top sum differs in probability by $o(1)$ from

$$
\frac{(|X_a|\sqrt{Q_a}/n)^d}{d!}
   \langle T,\mathcal H_d(U_a)\rangle. \tag{F}
$$

To check this, expand the Gaussian Wick polynomial in the independent $H_i$ using its generating function. Terms with all row labels distinct equal the top sum exactly, with the factor $d!$ accounting for their permutations. By orthogonality of different Wick multi-degrees the fraction of the variance carried by repeated labels is the collision probability in $d$ independent draws with weights $g _ {ia}^2/Q_a$. Indeed the row coefficient in the symmetric kernel is the product of the $d$ normalized scalar weights. The fraction is at most $\binom d2\sum_i g _ {ia}^4/Q_a^2=o _ {\mathbb P}(1)$. The total conditional variance of (F) is $(|X_a|^2 Q_a/n^2)^d\Vert T\Vert ^2/d!\to\theta^2$. Conditional Chebyshev with a truncation of these random bounds proves the claim.

## 5. The Gaussian limit

For each $1\le j<d$, the $j$-fold contraction satisfies

$$
\Vert T\otimes_j T\Vert _ {\rm HS}
\le\Vert T\Vert _ {\rm op,split}\Vert T\Vert _ {\rm HS}=O(\sqrt n)=o(\Vert T\Vert ^2).
$$

This is the matrix inequality for a flattening times its transpose. By [Nualart and Peccati, Theorem 1](https://arxiv.org/pdf/math/0503598#page=3), the normalized Wick polynomial $\langle T,\mathcal H_d(U)\rangle/(\sqrt{d!}\Vert T\Vert )$ converges to a standard Gaussian. All kernels may be embedded by zero extension into a fixed separable Hilbert space. The two normalized polynomials are asymptotically independent. Conditionally write $U_2=rU_1+\sqrt{1-r^2}\thinspace V$ with $V$ standard Gaussian independent of $U_1$. Substituting $V$ for $U_2$ in the normalized Wick polynomial has mean squared error $2(1-(1-r^2)^{d/2})$ by the Gaussian generating function. This tends to zero in probability and is bounded. Combining (E) and (F) proves (A).

The proof extends to a fixed list of inputs matching through order $d-1$. Use differences from one reference, assume the pairwise inner products divided by $n$ converge, and apply the same argument to each fixed linear combination. When the limiting norm of a combination is zero, the conditional variance estimate in (F) suffices. The covariance of the limiting score vector is the limiting Gram matrix multiplied by $c^d/d!$ and its means shift by the corresponding columns. This statement concerns the scores. For the later proposed sufficiency argument see [continuation](continuation.md) and [finite decisions](regret.md).

## 6. A consequence we can already separate from optimality

If $\rho>0$ and $k/n^{1-1/d}\to\infty$, keep only $\lfloor b n^{1-1/d}\rfloor$ random directions for any fixed $b>0$. The retained space is Haar marginally and its optimal accuracy is bounded above by that with all $k$ directions. Take $n\to\infty$ first, then $b\to\infty$ in (A). This proves $P_n^{\ast}\to1$ in probability under the Poincaré input. Thus a universal Gaussian approximation result in TV beyond this critical dimension is impossible for the corresponding moment class. The remaining problem is to bound **all** possible tests at and below the critical scale.
