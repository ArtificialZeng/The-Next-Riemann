# Compression and an integration formula for dependent coordinates

**Proof draft.** Let $A$ be a Haar $k \times n$ orthonormal row matrix, $k\sim c n^{1-1/d}$ for fixed $0<c<\infty$ and $d\ge3$. Write $r=k/n$. Suppose the centered isotropic input $X$ has all moments and satisfies the Poincaré inequality for smooth functions with constant bounded independently of $n$. One can invoke [Bizeul, Klartag and Lehec, Theorem 1.1](https://arxiv.org/pdf/2610.05474#page=2) for the log-concave application. Write $Y=aAX+\epsilon G$, where $G$ is an independent standard Gaussian in $\mathbb R^k$, $a\ge0$, $a^2+\epsilon^2=1$, $\epsilon>0$. All orders appearing below are fixed before taking limits. The conclusions are uniform in $a$ with the displayed dependence on $\epsilon$.

## 1. Three compression estimates

Use $O _ {\mathbb P}$ for tightness after division by the indicated scale, over the choice of frame. Slot permutations have norm one.

**(i) Arbitrary tensors.** If a tensor $H$ has $m$ designated ambient slots, with arbitrary further Hilbert-space coefficients, then

$$
\mathbb E_A\Vert A^{\otimes m}H\Vert ^2\le C_m r^{\lceil m/2\rceil}\Vert H\Vert ^2. \tag{1}
$$

Only designated slots are compressed. For a proof take $D$ with independent $N(0,1/n)$ entries, so $A=(DD^\top)^{-1/2}D$ is Haar and independent of $DD^\top$ by right invariance. With probability tending to one $\Vert DD^\top-I\Vert _ {\rm op}=o(1)$. Indeed for a unit vector the corresponding squared length is $\chi_n^2/n$. Use deviations $(k/n)^{1/4}$, the exponential Chernoff bound $2e^{-c_0\sqrt{kn}}$ from its moment generating function, and a $1/4$-net of cardinality at most $9^k$ by volume packing. Approximation on this net bounds the operator norm by twice the maximal quadratic error. Thus it suffices to give (1) for $D$.

Expand the squared norm and pair the $2m$ Gaussian entries. Each row label occurs once on each copy of $H$ before pairing. Let there be $l$ pairs internal to the first copy. There are also $l$ internal pairs on the second. Row labels are constant along each connected component of the pairings after the two occurrences of every label are identified. The $l$ disjoint internal pairs of the first copy already force at least $l$ identifications. The row sum is at most $k^{m-l}$. Column summation takes $l$ partial traces on each tensor and contracts the remaining slots across the two copies. Cauchy–Schwarz bounds each trace by $\sqrt n$ times the original norm. The contribution is at most $n^{-m}k^{m-l}n^l\Vert H\Vert ^2$. Summing the finitely many pairings gives (1). Indeed $l\le\lfloor m/2\rfloor$. For $H=I_n$ the exact ratio is $r$ for $m=2$. This example rules out an $r^m$ bound without restrictions.

**(ii) Symmetric tensors with bounded splits.** Let $H$ have fixed order $m\ge3$ and all nontrivial flattenings of operator norm at most $C$. Then $\Vert H\Vert ^2=O(n)$ by the one-slot split. For $m=d$,

$$
\Vert A^{\otimes d}H\Vert ^2=r^d\Vert H\Vert ^2+o _ {\mathbb P}(1),\tag{2}
$$

and the corresponding bounds at higher orders are given in (3).

To justify the sharper trace accounting, when $0<2l<m$ the split at $2l$ gives $\Vert \mathrm{Tr}^l H\Vert \le C n^{l/2}$, by contraction with $I_n^{\otimes l}$. Thus the contribution from such a pairing is bounded by $C' r^{m-l}$, which is $o(n r^m)$ only for $l<d$. For $2l=m$, use the split at $m-2$ and take one more trace to get the same bound $C n^{l/2}$ for $m\ge4$. Therefore the **general higher-order estimate** we need and use is

$$
\Vert A^{\otimes m}H\Vert ^2=O _ {\mathbb P}(n r^m+r^{\lceil m/2\rceil}),\qquad m>d . \tag{3}
$$

No bound by $n r^m$ alone is needed. For $m=d$ all internal-trace contributions are $o(1)$. With no internal pairs, nonidentity permutations give at most $C k^{d-1}n^{1-d}=o(1)$ and the identity gives $r^d\Vert H\Vert ^2$.

Here is concentration for $m=d$. First sum only over ordered distinct Gaussian rows in the squared norm. Its expectation is $(k) _ d n^{-d}\Vert H\Vert ^2$, where $(k) _ d$ is the falling factorial. Two summands are independent unless they share a row. Each nonnegative summand has second moment bounded by $3^d n^{-2d}\Vert H\Vert ^4$, by integrating one Gaussian at a time and using Cauchy–Schwarz on remaining tensor components. The variance of the sum is $O(k^{2d-1}n^{-2d}\Vert H\Vert ^4)=o(1)$. The remaining nonnegative sum has mean $o(1)$ by the full pairing calculation. The near-isometry of $(DD^\top)^{-1/2}$ transfers the conclusion to $A$, and likewise (3) for each higher order.

**(iii) All nontrivial splits after projection** satisfy

$$
\Vert A^{\otimes m}H\Vert _ {\rm op,split}=O _ {\mathbb P}(\sqrt{r\log n}) \qquad(m\ge3). \tag{4}
$$

To see this, choose a slot on a side with at least two slots, call it the left side, and compress only that slot by $D$. Write $H_j$ for its slices, mapping the right side to the remaining left slots. The compressed map is the rectangular Gaussian series with coefficients $e_i\otimes H_j/\sqrt n$ for $1\le i\le k$, $1\le j\le n$. Its two variance matrices are $I_k\otimes\sum_jH_jH_j^\top/n$ and $r\sum_jH_j^\top H_j$. Both sums have norm at most $C^2$ by the two original splits, since a nonempty left side remains. Apply [Tropp, Corollary 4.2](https://arxiv.org/pdf/1004.4389#page=15), with dimensions polynomial in $n$. Pass to $A$ on this slot and use that every other slot compression has norm one. No independence between different uses of $A$ is assumed.

## 2. An expansion for the expectation of a polynomial times any test

For any vector $U$ write $K_U$ for the formal log moment series and $W_p^U$ for the Appell tensors as in [the polynomial proof](achievability.md). Use ordered tensor indices, with

$$
M _ {p,j}^U=\frac1{j!}\mathbb E[W_p^U(U)\otimes W_j^U(U)] .
$$

The first set of slots is output. This is the $(p,j)$ derivative at zero of $\exp(K_U(z+w)-K_U(z)-K_U(w))$ divided by $j!$. We work on symmetric tensor powers with the inherited Hilbert–Schmidt norm. For $p\ge1$ and any fixed $R$,

$$
\mathbb E[W_p^Y(Y)h(Y)]=\sum _ {j=1}^R M _ {p,j}^Y\thinspace\mathbb E\nabla^j h(Y)+\mathcal E_p(h), \tag{5}
$$

where for smooth compactly supported $h$,

$$
\Vert \mathcal E_p(h)\Vert \le
O _ {\mathbb P}\left(n^{p/2} r^{\lceil (R+1-p)/2\rceil/2}\epsilon^{-(R+1)}\right)\Vert h(Y)\Vert _ {L^2},\qquad R\ge p. \tag{6}
$$

More strongly the tensor of errors, represented as a function of $Y$ by duality, has the same bound in $L^2$ of its **entire** norm. This distinction is important when the output dimension grows.

Proof. Start with the centered tensor $U_0=W_l^X(X)$, $1\le l\le p$. Iterating Poincaré on Appell derivatives gives $\mathbb E\Vert U_0\Vert ^2\le C_l n^l$. For each component of any centered square-integrable tensor $U$ the functional $\nabla f\mapsto\mathbb E[U f]$ has norm at most $C_P^{1/2}\Vert U\Vert _ 2$ on the closure of gradients, by Poincaré. Represent it by a square-integrable vector in that space and apply this procedure componentwise. Thus obtain $V_1$ representing $U_0$, then $V_2$ representing $V_1-\mathbb E V_1$, and so on. Their summed squared $L^2$ norms at any fixed stage are $O(n^l)$. They are chosen before the frame. For a test of $X$, this gives the derivatives through order $m$ with constant coefficients $\mathbb E V_j$ and a remainder with $V _ {m+1}$ multiplying derivative $m+1$. Only symmetrized derivative slots matter. Applying the formula to polynomials of degree at most $m$ identifies the constants as $M^X _ {l,j}$, by testing the truncated exponential and dividing by its formal expectation. Cutoffs justify polynomials by finite moments.

Now expand the order $p$ Appell tensor of $Y$ by multiplying the independent generating functions of $aAX$ and $\epsilon G$. With $l$ input slots and $p-l$ Gaussian slots, integrate those Gaussian slots by parts, producing $p-l$ derivatives and a factor $\epsilon^{2(p-l)}$. For $l=0$ this is exact. Otherwise apply the preceding representation to the remaining input with $m=R-(p-l)$. Its derivative slots are projected by $aA$, and its $l$ output slots by the same map. The resulting constant coefficients through $R$ are exactly $M^Y _ {p,j}$ by the same polynomial argument. The random remainder has $m+1$ projected derivative slots and $l$ projected output slots. Bound output projections by contractions and apply (1) to the derivative slots, treating $X$ as part of the coefficient Hilbert space. This costs in $L^2$ at most $O _ {\mathbb P}(n^{l/2}r^{\lceil(m+1)/2\rceil/2})$.

Transfer the total $R+1$ derivatives in that remainder to the independent Gaussian by integration by parts. This multiplies by $\epsilon^{-(R+1)}$ and contracts with its Hermite tensor. The $p-l$ Gaussian output slots created earlier are **free indices** of that Hermite tensor. Summing their squared norms costs at most $k^{p-l}(R+1)!$ by the Gaussian isometry. Along with $n^l$ this costs at most $n^p$ in squared norm. Conditional expectation onto $Y$ is an $L^2$ contraction. This proves (6) with its stronger interpretation. The inequality follows simultaneously for all $a$ with the displayed noise factor, since the input tensors, projections and estimates preceding the Gaussian transfer are independent of $a$.

## 3. Matrix form

Let $f$ be the positive smooth density of $Y$ and $D_j^f=(-1)^j\nabla^j f/f$. Gaussian integration by parts gives $\mathbb E\Vert D_j^f\Vert ^2\le j! k^j\epsilon^{-2j}$ and, for any deterministic coefficient map $C$,

$$
\Vert C D_j^f\Vert _ {L^2(f)}\le \sqrt{j!}\epsilon^{-j}\Vert C\Vert _ {\rm HS}. \tag{7}
$$

Consequently (5) is an $L^2(f)$ identity $W_p^Y=\sum _ {j\le R}M _ {p,j}^Y D_j^f+E_p^f$ with (6) for the whole tensor $E_p^f$.

For $p,j\ge1$, expansion of the mixed exponential gives

$$
M _ {p,j}^Y=\mathbf1 _ {p=j}I+N _ {p,j}^f,\qquad
\Vert N _ {p,j}^f\Vert _ {\rm op}=O _ {\mathbb P}(n^{-\lambda}),\qquad\lambda=1/(3d). \tag{8}
$$

Indeed each factor in a mixed partition meets both sides. The all-covariance terms give the identity on symmetric powers. Every other term includes a cumulant of order at least three. Each cumulant of the input has bounded operator norm across every nonempty split by [the Appell argument](achievability.md). For each projected higher cumulant (4) supplies the displayed bound since $\sqrt{r\log n}=O(n^{-\lambda})$. Tensor products and permutations preserve the required estimate. Only fixed orders are involved.

The [comparison argument](noisy.md) uses just one such factor of improvement per nonidentity matrix. It does not replace different slots of one random frame by independent frames.
