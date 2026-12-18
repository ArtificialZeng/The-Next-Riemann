# An independent background can change optimal classification from chance to certainty

**Counterexample to the [original proposal 06](../projections/06-instruments.md). Proof draft, 18 December 2026.** The proof below is self-contained up to elementary Gaussian, concentration and probability facts. It uses neither the proposed proof of 05 nor a conjecture about estimation algorithms. Independent review is pending.

## The claim

There are two sequences of binary experiments satisfying all the hypotheses of 06. Their signal coordinates have exactly the same laws in the two experiments. Only the common, independent, label-independent background changes.

| Background | Known exact random projection P | Calibrated Gaussian observation N |
|---|---:|---:|
| Standard Gaussian | $1/2$ | $1/2$ |
| Centered exponential | $1$ | $1/2$ |

Entries are **limits of optimal equal-prior success**, in probability over the instrument for P. In particular the second row alone refutes 06 by the largest possible binary equal-prior gap. The two rows together exclude every universal replacement by coordinatewise independent Gaussian noise with any calibration depending only on $n,k$. Those noisy experiments have identical optimal success at every finite $n$ across backgrounds.

## 1. The laws and scales

Let $n$ tend to infinity and put

$$
s=\lfloor n^{1/8}\rfloor,\qquad N=n-s,\qquad
k=\lfloor n/(\log n)^{1/4}\rfloor,\qquad r=k/n .
$$

Eventually $s<k<N$, $r\to0$ and $r^3\log s\gg\log\log s$. The letters $s,N$ denote signal and background dimensions. Write

$$
q=\frac{\log s}{1-r-r^3/2},\quad w=\sqrt q,\quad
\delta=\frac1{16q},\quad \beta=w e^{-(q-1)/2}.
$$

All definitions are for sufficiently large $n$. The first $s$ coordinates $S_j$ are independent and have common density, under label $\pm$,

$$
\varphi(x)\big[1\pm\delta(\sin(wx)-\beta\sin x)\big]
$$

with $\varphi$ the standard Gaussian density. This is the odd perturbation from the earlier research notes, with a new scaling. The remaining $N$ coordinates of $Z$ are independent of $S$ and each other, all either standard Gaussian or $\mathrm{Exp}(1)-1$, with the same choice under both labels. The vector is $X=(S,Z)$. Choices precede the independent random instrument.

The sine corrections are odd so mass and second moment are unchanged. The identity $\mathbb E[G\sin(tG)]=t e^{-t^2/2}$ for standard normal $G$ gives zero mean. Writing the correction as $u(x)$, $\Vert u\Vert _ \infty=o(1)$ and $\Vert u''\Vert _ \infty\le1/16+o(1)$. The second derivative of the log density is at most $-1+\Vert u''\Vert _ \infty/(1-\Vert u\Vert _ \infty)<0$. Both full laws are isotropic and log-concave. All coordinates are independent. In particular the example does not depend on extreme correlations among the original coordinates.

## 2. Two scalar channels on opposite sides of the transition

Consider independent readings $\sqrt t\thinspace S_j+\sqrt{1-t}\thinspace G_j$ with independent standard normals. Relative to $\varphi$ the scalar output densities are $1\pm u_t$, where

$$
u_t(y)=\delta\left[e^{-q(1-t)/2}\sin(\sqrt{qt}\thinspace y)
-\beta e^{-(1-t)/2}\sin(\sqrt t\thinspace y)\right].
$$

This is direct Gaussian conditioning. At $t=r$,

$$
s\delta^2 e^{-q(1-r)}=\delta^2 e^{-q r^3/2}\to0,\qquad
s\delta^2\beta^2\to0 .
$$

The integral of the squared product likelihood relative to the $s$-dimensional standard Gaussian is $(1+\int u_r^2\varphi)^s\to1$. Both laws tend to this reference in TV by Cauchy–Schwarz. This proves the N column, since the background factor cancels in likelihood ratios.

Conversely if $t=r+(2+o(1))r^3$, then

$$
s\delta^2 e^{-q(1-t)}=\delta^2 e^{(3/2+o(1))qr^3}\to\infty .
$$

Indeed $q r^3$ grows on the order of $(\log n)^{1/4}$, which dominates $\log q$. Since $qt\to\infty$, the reference second moment of $\sin(\sqrt{qt}\thinspace G)$ tends to $1/2$, and $\beta e^{q(1-t)/2}=O(\sqrt q\thinspace e^{-qt/2})\to0$. The sum of those sines of the observations has opposite means of magnitude asymptotic to $s\delta e^{-q(1-t)/2}/2$ and variance at most $s$. Its sign classifies correctly with probability tending to one by Chebyshev's inequality. These conclusions are uniform for $t$ in $[r+r^3,r+3r^3]$. For a common shift from $r$ of $o(r^3)$ the first conclusion still holds.

## 3. Decomposing the known instrument

Write $A=[A_S,A_Z]$ for a Haar $k$-frame with orthonormal rows. Put $B=A_S^\top A_S$. Almost surely $0<B<I$ and $Q_1=A_S B^{-1/2}$ has orthonormal columns. Complete to an orthogonal matrix $[Q_1,Q_2]$ measurably using only $A_S$. Then

$$
Q_1^\top AX=B^{1/2}S+(I-B)^{1/2} U Z,\qquad Q_2^\top AX=V Z ,
$$

with $U=(I-B)^{-1/2}Q_1^\top A_Z$ and $V=Q_2^\top A_Z$. Their combined rows form an orthonormal frame in $\mathbb R^N$. Conditional on $A_S$, this frame is Haar by right invariance on the last $N$ coordinates. Conditional also on $V$, the $s$ rows of $U$ are uniform in the orthogonal complement of the row space of $V$. Define

$$
P=V^\top V,\quad H=I-P,\quad m=k-s,\quad D=N-m=n-k,\quad p=m/N .
$$

Thus $p=r+O(s/n)$. The background projection $PZ=V^\top Q_2^\top AX$ is **observed exactly**. Neither $HZ$ nor $Z$ itself is supplied. This distinction is what makes the correction in §5 useful.

We will use the estimates

$$
\Vert B-rI_s\Vert _ {\rm op}=O _ {\mathbb P}(s\sqrt{\log n/n}),\quad
\max _ {ij}|P _ {ij}-p\mathbf1 _ {i=j}|=O _ {\mathbb P}(\sqrt{\log n/n}). \tag{1}
$$

For each fixed unit vector its squared projection length is a ratio of independent chi-square variables $X_1/(X_1+X_2)$ of degrees rank and codimension. Their moment generating functions give deviations $O(\sqrt{n\log n})$ from their means with any desired fixed polynomial tail by increasing the constant. Use coordinate vectors and their normalized pairwise sums and differences, then polarize and take a union bound. The first bound uses the maximum entry times $s$. In particular $s\Vert B-rI\Vert _ {\rm op}^2/r=o _ {\mathbb P}(1)$.

For Gaussian background $UZ$ is standard Gaussian and independent of $VZ$ for every instrument. On multiplying the first observation by $(I-B)^{-1/2}$ we obtain $L S+G_s$ with

$$
L=(I-B)^{-1/2}B^{1/2},\qquad L_0=\sqrt{r/(1-r)}\thinspace I_s .
$$

One may replace $L$ by $L_0$ at cost $o _ {\mathbb P}(1)$ in conditional TV. Indeed on the event that the eigenvalues are in $[r/2,2r]$, the mean value theorem gives $\Vert L-L_0\Vert _ {\rm op}\le C\Vert B-rI\Vert _ {\rm op}/\sqrt r$. Conditional on $S$ the Gaussian translation distance is at most $C\Vert (L-L_0)S\Vert$, and $\mathbb E\Vert S\Vert ^2=s$. Now apply (1) and §2 at $t=r$. This proves the first row of the table.

## 4. The correction and its residual energy

Take the centered exponential background. Its third moment is 2 and its fourth cumulant is 6. Form the observed vector $W$ and the unobserved residual $R$,

$$
W_i=(PZ) _ i^2-P _ {ii},\qquad R=H(Z-W).
$$

We claim

$$
\frac{\Vert R\Vert ^2}{D}=1-2r^2+o _ {\mathbb P}(r^2). \tag{2}
$$

The randomness includes $V$ and $Z$. In the following expectation hold $P$ fixed. Put $M=P\circ P$ for the entrywise square. Independence and centering give

$$
\mathbb E Z W^\top=2M,\quad
\mathbb E WW^\top=2M+6M^2,\quad
\mathbb E\Vert R\Vert ^2=D-2\mathrm{tr}(HM)+6\mathrm{tr}(HM^2).
$$

For example the second identity uses the two crossed pairings of four linear forms, with covariance matrix $P$, plus the fourth cumulant when all four original indices coincide. The square $M^2$ here is ordinary matrix multiplication.

By (1), $\mathrm{tr} M=Np^2+o _ {\mathbb P}(Nr^2)$. Also $\mathrm{tr}(PM)=\sum _ {ij}P _ {ij}^3=O _ {\mathbb P}(Np^3+Np\sqrt{\log n/n})$ using $\sum P _ {ij}^2=m$. The nonnegative matrix $M$ has row sums $P _ {ii}$ and is positive semidefinite by the Gram representation $P _ {ij}^2=\langle Pe_i\otimes Pe_i,Pe_j\otimes Pe_j\rangle$. Hence $0\le\mathrm{tr}(HM^2)\le\Vert M\Vert _ {\rm op}\mathrm{tr}M=O _ {\mathbb P}(Nr^3)$. This proves (2) for the conditional expectation.

For concentration, the exponential input satisfies $\mathrm{Var}(F)\le4\mathbb E\Vert \nabla F\Vert ^2$ for polynomials. In one dimension integrate $(F(x)-F(0))^2 e^{-x}$ by parts on the half-line, apply Cauchy–Schwarz, then translate. Tensorize by successive conditioning. Differentiating $F=\Vert R\Vert ^2$ gives

$$
\nabla F=2(I-2P\mathrm{diag}(PZ))R .
$$

Thus $\mathrm{Var}(F\mid P)\le C\mathbb E[(1+\Vert PZ\Vert _ \infty^2)\Vert R\Vert ^2\mid P]=O(N^{3/2})$ uniformly in $P$. In detail each $(PZ) _ i$ has bounded eighth moment by expansion of independent centered terms with squared weights summing to $P _ {ii}\le1$. Therefore $\mathbb E\Vert PZ\Vert _ \infty^4=O(N)$ and $\mathbb E\Vert R\Vert ^4=O(N^2)$ by $\Vert R\Vert \le\Vert Z\Vert +\Vert W\Vert$ and Cauchy–Schwarz. Chebyshev suffices since $N^{-1/4}=o(r^2)$. This proves (2).

## 5. A legal rule and its average performance

From the first vector in §3 compute

$$
T=(I-B)^{-1/2}Q_1^\top AX-UW=LS+UR .
$$

Every term **on the left** is known to the observer. The identity uses $UH=U$. In particular the correction depends on the same sample as the signal and does not require training or an independent replicate.

For the analysis of this one rule, condition on $A_S,V,Z,S$ and average over the remaining $U$. Then $UR$ is the first $s$ coordinates of a uniform sphere of radius $\Vert R\Vert$ in $D$ dimensions. Its law is $o(1)$ in TV from that of $\tau G_s$, $\tau^2=\Vert R\Vert ^2/D$, since $s/D\to0$. This is the spherical projection estimate of [Diaconis and Freedman](https://www.numdam.org/article/AIHPB_1987__23_S2_397_0.pdf#page=3). For this choice of $s$ it also follows immediately from the density ratio on the sphere of radius $\sqrt D$ relative to a standard Gaussian,

$$
\frac{\Gamma(D/2)}{\Gamma((D-s)/2)}(2/D)^{s/2}
e^{\Vert x\Vert ^2/2}\left(1-\Vert x\Vert ^2/D\right) _ +^{(D-s-2)/2}.
$$

The prefactor tends to one by Stirling and $s^2/D\to0$. On $\Vert x\Vert ^2\le 2s$ the remaining log ratio is $O(s^2/D)=o(1)$ and the Gaussian probability of that set tends to one. Equal mass gives TV convergence. Rescale by $\tau$. The case $\tau=0$ is immediate.

On the event $\tau\ge1/2$, the replacement of $L$ by $L_0$ has the same $o(1)$ mean TV cost as in §3. We may therefore analyze the test on

$$
T _ {\ast}=\sqrt{r/(1-r)}\thinspace S+\tau G_s .
$$

The signal is independent of $\tau$ and $G_s$. It is essential that the decoder does **not** know $\tau$. Use the deterministic positive frequency

$$
u _ {\ast}=\frac{w\sqrt{r/(1-r)}}{r/(1-r)+1-2r^2}
$$

and choose the positive label precisely when $\sum _ {j\le s}\sin(u _ {\ast} T_j)>0$. This rule uses no residual norm. For $a=\sqrt{r/(1-r)}$ and $b _ \tau=a^2+\tau^2$, the effective signal fraction is

$$
t _ \tau=a^2/b _ \tau=r+2r^3+o _ {\mathbb P}(r^3)
$$

by (2). For a deterministic frequency $u>0$ Gaussian integration shows the mean of $\sin(u T _ {\ast,j})$ under label $\pm$, given $\tau$, is

$$
\pm\frac{\delta}{2}\left[
 e^{-q(1-t _ \tau)/2-b _ \tau(u-wa/b _ \tau)^2/2}
 (1-e^{-2wau})
-\beta e^{-(1+b _ \tau u^2-2au)/2}(1-e^{-2au})\right]. \tag{3}
$$

At $u=u _ {\ast}$ the mismatch cost $b _ \tau(u _ {\ast}-wa/b _ \tau)^2=O _ {\mathbb P}(q r^5)=o _ {\mathbb P}(1)$ because $q=O(\log n)$ and $r\sim(\log n)^{-1/4}$. Also $wau _ {\ast}\to\infty$. The $\beta$ term is bounded by $\beta$ since $1+b _ \tau u^2-2au\ge0$, and $\beta e^{q(1-t _ \tau)/2}\to0$ in probability. Thus with probability tending to one the two means have opposite signs and magnitudes at least $\delta e^{-q(1-t _ \tau)/2}/4$. Conditional independence gives variance of the sum at most $s$. The estimate in §2 on $t _ \tau\in[r+r^3,r+3r^3]$ proves that the error averaged over the frame and sample tends to zero.

Finally, a bounded nonnegative conditional error tending to zero in mean tends to zero in probability over the known frame by Markov. This last step applies to the **actual rule on the actual observations**. There is no assertion that $UR$ is Gaussian conditional on a fully revealed frame. This proves the second row.

## 6. Consequences and scope

The two label priors are $1/2,1/2$ and the loss matrix is ordinary zero-one error. The conditional risk gap in 06 tends to $1/2$. For any scalar Gaussian channel applied separately to all input coordinates, regardless of its dimension-dependent calibration, the background is an independent factor common to both labels. Thus the two rows always have identical noisy risks. No such universal scalar calibration can replicate both projected experiments, even approximately.

The failure occurs with $k=n^{1-o(1)}$ and $k/n\to0$. It does not decide the [earlier fixed-order claim](../projections/05-decision.md). The label signal lives on only $s$ coordinates and its relevant frequencies grow with dimension. All fixed-order joint cumulant gaps even tend to zero in absolute Hilbert–Schmidt norm, since they are bounded in squared norm by $s\delta^2 e^{-q}$ times a fixed polynomial in $q$, by Gaussian differentiation. This example concerns mathematical limits. No simulation at attainable dimension is presented as evidence for the asymptotic gap.
