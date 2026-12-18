# Two non-Gaussian inputs at the first separating order

**Working proof, 18 December 2026.** This draft gives a matching upper and lower bound for the example with common skewness in [the countertests](tests.md). It treats fixed-size independent blocks, both laws allowed to have nonzero common lower cumulants. The larger conjecture [05](05-decision.md) permits arbitrary dependence. This proof does not. It needs independent mathematical review.

The idea is to change the input distribution one block at a time, in the derivative of an interpolating product. This cancels the *shared* cumulants even when they separate both endpoints from a Gaussian. A second expansion identifies the derivative with multiplication by an observable polynomial. Normalization along this path then determines the limiting distribution of the polynomial.

## 1. Result

Fix integers $d\ge3$ and $b\ge1$. For $n=bN$, take independent blocks $X_i\in\mathbb R^b$ with one of two common laws $P_0,P_1$, both centered and of covariance $I_b$, with all moments finite. For each law assume it dominates a positive constant times Lebesgue measure on some open ball. The balls can differ. In particular the hypotheses hold for fixed full-dimensional isotropic log-concave densities. Assume moments through order $d-1$ coincide. Write

$$
T=\mathbb E_1 X_1^{\otimes d}-\mathbb E_0 X_1^{\otimes d},\qquad \rho=\Vert T\Vert _ {\rm HS}^2/b .
$$

Let $A=[A_1,\dots,A_N]$ have orthonormal rows, with $A_i$ the $k\times b$ column blocks. Given $A$, observe $Y=\sum_i A_i X_i$. For a Haar frame with $k/n^{1-1/d}\to c\in[0,\infty)$, the optimal equal-prior accuracy converges in probability over the frame to

$$
\Phi(\sqrt{v}/2),\qquad v=c^d\rho/d! .
$$

For $v>0$ the experiment admits a degree $d$ score with limiting laws $N(0,v)$ and $N(v,v)$ and asymptotic posterior $\sigma(S-v/2)$ in mixture mean square, where $\sigma$ is the logistic function. The assertion for $v=0$ is convergence of total variation to zero.

We prove a deterministic statement first. Use ordered Hilbert–Schmidt norms for tensors, operator norms for maps. With $P_t=(1-t)P_0+tP_1$, write $\kappa_j(t)$ for its order $j$ cumulant, and set

$$
B_j(t)=\sum_i A_i^{\otimes j}\dot\kappa_j(t),\quad
B=B_d=\sum_i A_i^{\otimes d}T,\quad v_n=\Vert B\Vert ^2/d!.
$$

Dots denote $t$ derivatives. Suppose

$$
\delta=\max_i\Vert A_i\Vert _ {\rm op}\le C n^{-\beta}\quad(\beta>0),\qquad
v_n\to v<\infty,\qquad
\sup _ {0\le t\le1}\Vert B_j(t)\Vert \to0\quad\text{for every fixed } j>d. \tag{1}
$$

The deterministic conclusion uses this $v$. Only finitely many higher orders, depending on $d,\beta$, are used in the proof. Section 7 verifies (1) in probability for Haar frames. The calculation also works for varying block laws with uniform moment and smoothing bounds, as specified in [the scope note](scope.md).

## 2. Smoothing bounded tests without a dimension factor

Temporarily add $\epsilon G$, an independent standard $k$-dimensional Gaussian multiplied by $\epsilon=n^{-2}$. Denote the resulting law by $F_t$. Write $Y$ for the smoothed variable through §6. For any fixed $m$, the sum $Z$ of all but at most $d$ blocks, plus this same independent Gaussian noise, satisfies

$$
\sup _ {x,\ \Vert f\Vert _ \infty\le1}\Vert \mathbb E\nabla^m f(Z+x)\Vert _ {\rm HS}\le C_m . \tag{2}
$$

Use smooth bounded tests with bounded derivatives, with no bound on the size of the derivatives in (2). One can also keep additional independent summands by conditioning. Constants are uniform in $t$ and the omitted indices.

Here is the proof. Each block has a representation in which, with the same fixed probability $\alpha>0$, it is a translated smooth bump of bounded Fisher information matrix. Choose a compactly supported bump proportional to a squared smooth function inside each ball, use the same smaller weight for both endpoints, and sample the endpoint first. Bump flags are independent of the sampled endpoints. Give each flagged index an independent uniform color in $\lbrace 1,\ldots,m\rbrace$. For each color $r$ form

$$
M_r=\sum _ {i\text{ of color }r} A_i A_i^\top.
$$

The expected matrix is at least $(\alpha/m)(1-d\delta^2)I$. Each summand has norm at most $\delta^2$. By [matrix Chernoff, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20), the probability that any $M_r$ fails to exceed $\alpha I/(4m)$ is at most $mk\exp(-c_m/\delta^2)$ for large $n$.

Condition on the flags, colors and endpoints. On good choices a derivative in direction $u$ can be transferred by integration by parts to blocks of color $r$, shifting each such block along $A_i^\top M_r^{-1}u$. These shifts induce exactly $u$ in output space. The resulting random vector multiplier is

$$
V_r=M_r^{-1}\sum _ {i\text{ of color }r} A_i(-\nabla\log h_i)(X_i),
$$

where $h_i$ is the bump density. It is centered and has covariance bounded by $C M_r^{-1}\preceq C_m I$. The integration identity follows by differentiating $h_i$ and is unaffected by its zero set. Transfer one derivative to each of the $m$ distinct colors. For any deterministic $m$-tensor $D$ the multiplier $\langle D,V_1\otimes\cdots\otimes V_m\rangle$ has second moment at most $C_m'\Vert D\Vert ^2$ by independence across colors. This gives (2) by duality. On bad choices transfer all derivatives to the Gaussian. Its Hermite tensor gives a bound $\sqrt{m!}\epsilon^{-m}$ in the same dual norm, absorbed by the exponentially small bad probability. For $m=0$ use the trivial bound.

The added Gaussian can be removed at the end. For $m=1$ on good flags apply the same transfer **without** smoothing to the derivative along any translation $x$, and integrate along the segment. On bad flags use the bound two on the change of a unit test. Taking $x=\epsilon G$ yields a variation norm difference at most $C\epsilon\sqrt k+2k\exp(-c/\delta^2)=o(1)$ between the original and smoothed observations, uniformly in $t$. Smooth compactly supported tests suffice to compute variation norms of finite Borel measures on Euclidean space by regularity.

## 3. A finite substitution rule

All generating functions below are formal jets. No exponential moments are required. Fix a set of at most $d$ special indices. At each such index $i$ replace the block law $P_t$ in an expectation of $f(Y)$ by a signed measure $\lambda_i$ of uniformly bounded absolute moments through order $R+1$, for a fixed $R$. Let $L_i(w),M(w)$ denote the formal moment series of $\lambda_i,P_t$ respectively. Define, through degree $R$,

$$
D(w)=\prod _ {i\ {\rm special}}\frac{L_i(A_i^\top w)}{M(A_i^\top w)}.
$$

Then the modified expectation equals

$$
\mathbb E_t[D(\nabla)f(Y)]+O_R(\delta^{R+1})\Vert f\Vert _ \infty. \tag{3}
$$

All denominators have constant coefficient one. The left side integrates against signed measures without normalization.

Indeed, condition first on the special blocks and expand $h(x)=\mathbb E f(Z+x)$ at zero for the remaining smoothed sum $Z$. Its derivatives through order $R+1$ are bounded in Hilbert–Schmidt norm by (2). The residual at the sum of the special block images is bounded after integration by $C_R\delta^{R+1}$. On the right, the homogeneous coefficient of degree $j$ of $D$ has norm at most $C_R\delta^j$, since the special input dimension is bounded. Taylor expand the corresponding derivative of $h$ through order $R-j$ and integrate with the original special laws. The remainder is of the same order. Polynomial terms agree by multiplication of the formal series by the original moment series of the special blocks. This proves (3), also componentwise for a fixed finite list of signed measures.

Choose $R\ge d+1$ so large that $n^d\delta^{R+1}=o(1)$. Differentiating the product law at $t$ replaces one block in turn by $P_1-P_0$. In (3) its ratio is $\partial_t\log M$. The first $d-1$ coefficients vanish. The degree $d$ coefficient of the summed ratios is $B/d!$. The higher summed coefficients are $B_j(t)/j!$. Consequently (1) and (2) give

$$
\frac{d}{dt}\mathbb E_t f(Y)=\frac1{d!}\langle B,\mathbb E_t\nabla^d f(Y)\rangle+o(1)\Vert f\Vert _ \infty . \tag{4}
$$

Every error is uniform in $t$. Uniformity over the test is essential here.

## 4. Turn differentiation of the test into multiplication of the measure

Let $K_t$ be the formal cumulant series of $F_t$ and $W_j^t$ its Appell tensors, generated by $\exp(z\cdot Y-K_t(z))$. Set

$$
S_n(Y)=\langle B,W_d^0(Y)\rangle/d! .
$$

Since the lower cumulants are constant and the $d$-th changes linearly, $\langle B,W_d^t(Y)\rangle/d!=S_n(Y)-tv_n$ exactly.

We claim that, with the same uniform error,

$$
\mathbb E_t[(S_n(Y)-tv_n)f(Y)]
=\frac1{d!}\langle B,\mathbb E_t\nabla^d f(Y)\rangle+o(1)\Vert f\Vert _ \infty . \tag{5}
$$

To see this, take the $d$-th derivative in $z$ at zero of the formally tilted expectation $\mathbb E_t[e^{z\cdot Y-K_t(z)} f(Y)]$, contracted with $B/d!$. The Gaussian factor in the tilt translates the Gaussian by $\epsilon^2 z$. Each block contributes the factor $\exp(z\cdot A_i X_i)/M(A_i^\top z)$. A coefficient of degree $p$ on that block is the order $p$ block Appell polynomial times its original probability law, pushed into the output tensor by $A_i^{\otimes p}$ and divided by $p!$. Only blocks receiving a positive degree are special. There are at most $d$ of them.

Apply (3) at these blocks with the Appell-weighted signed measures on the **input** coordinates. All their fixed absolute moments are uniformly bounded. For Gaussian translation derivatives, apply the same Taylor proof with the corresponding derivatives already on $h$, using (2) through $R+d+1$. For clarity, a term with $l$ Gaussian slots and positive block degrees summing to $d-l$ has at most $b^{d-l}$ input components per fixed list of blocks. Its remaining Gaussian test derivatives are contracted with the $l$-tensor obtained by inserting the corresponding columns of the $A_i$ into $B$ and multiplying by $\epsilon^{2l}$. That tensor has norm bounded by $C_d\Vert B\Vert$. The Hilbert–Schmidt bound (2) controls the entire contraction, including the Taylor remainder, with no sum of $k^l$ absolute coordinate errors. Thus total error is $O(n^d\delta^{R+1})\Vert f\Vert _ \infty$.

The resulting formal differential operator is obtained by taking $z$-degree $d$ and replacing $w$ by $\nabla$ in

$$
\exp\lbrace K_t(z+w)-K_t(z)-K_t(w)\rbrace . \tag{6}
$$

Indeed each normalized block tilt contributes $M(A_i^\top(z+w))/(M(A_i^\top z)M(A_i^\top w))$, and the Gaussian contributes $e^{\epsilon^2 z\cdot w}$. Retain total $w$-degree through $R$ on the block factors before multiplying by the Gaussian factor. Equivalently one may truncate at $R$ on the full product. In the first convention extra terms have at least one Gaussian factor and are $O(\epsilon^2)$ after contraction by the operator bounds below.

For those bounds, the order $j$ cumulant of $F_t$ for $j\ge3$ is $\sum_i A_i^{\otimes j}\kappa_j(t)$. Across a split into $p,q\ge1$ slots its operator norm is at most

$$
C_j\delta^{j-2}. \tag{7}
$$

Indeed the map $U_p:(u_i) _ i\mapsto\sum_i A_i^{\otimes p}u_i$ on the orthogonal sum of the block tensor spaces has norm at most $\delta^{p-1}$. First apply $A_i$ in the last $p-1$ slots of each block, then apply the row isometry $A$ in the first slot. The split operator is $U_p\thinspace{\rm diag}(\kappa_j(t) _ {p|q})\thinspace U_q^\top$. Order two gives $(1+\epsilon^2)I$. The same bounds hold with the Gaussian factor separated.

Every factor from expanding the exponent in (6) has at least one $z$ and one $w$ slot. Products are tensor products of split operators up to permutations, hence have norm bounded by the product of their bounds. For fixed degrees only finitely many such terms occur. Every term involving a cumulant of order at least three is $O(\delta)$ after contraction against $B$ and the expected derivatives by (2). The sole surviving term is $(z\cdot w)^d(1+\epsilon^2)^d/d!$. After differentiating and contracting this gives (5). In particular large *Hilbert–Schmidt* norms of shared low cumulants are harmless here. Only their mixed operator norms enter.

## 5. An equation in total variation

Together (4) and (5) prove

$$
\sup _ {t\in[0,1]}\Vert \dot F_t-(S_n-tv_n)F_t\Vert _ {\rm var}=o(1). \tag{8}
$$

The norm is the absolute mass of a signed measure. The path is a finite polynomial of signed measures in $t$. The test $S_n$ does not depend on $t$.

The score has uniformly bounded second moment for every $t$. Its mean is $tv_n$. For its variance, use the coefficient of bidegree $(d,d)$ in (6) with $w$ another tilt. It gives the second moment of the two centered Appell tensors. The same split-operator proof bounds the variance by $C_d\Vert B\Vert ^2$ and in fact gives $v_n+o(1)$ uniformly. This argument requires only fixed moments.

On $|S_n|\le L$ for fixed $L$, multiply (8) by $e^{-t S_n+t^2v_n/2}$ and integrate. All multipliers are uniformly bounded there. Thus

$$
\sup _ {0\le t\le1}\big\Vert \mathbf1 _ {\lbrace |S_n|\le L\rbrace }
[F_t-e^{tS_n-t^2v_n/2}F_0]\big\Vert _ {\rm var}\to0 . \tag{9}
$$

This step avoids assuming that the exponential of an unbounded score polynomial is integrable.

## 6. Normalization determines the limiting experiment

Along any weakly convergent subsequence of the score under $F_0$ write its limit as $Z$. Such subsequences exist by the second moment bound. For every fixed $t$, (9) implies convergence under $F_t$ against continuous compactly supported functions of the score to the tilted law $e^{tz-t^2v/2}\mathcal L(Z)(dz)$. Uniform tightness under $F_t$ shows that this law has mass one. Hence

$$
\mathbb E e^{tZ}=e^{t^2 v/2}\quad(0\le t\le1).
$$

This identifies $Z$ as $N(0,v)$, including the point mass if $v=0$. For example tilt at $1/2$ to have an ordinary moment generating function on a neighborhood of zero, use uniqueness there, and undo the tilt. The argument applies to each subsequence. Under $F_1$ the limit is $N(v,v)$.

Equation (9) at $t=1$ now shows that the TV distance of the endpoints tends to $2\Phi(\sqrt v/2)-1$. Integrate the absolute difference on $|S_n|\le L$, choose continuity points of the limit, and bound the discarded mass by the two second moment bounds before sending $L$ to infinity. On the same set the mixture mean absolute error of the posterior predicted by $\sigma(S_n-v_n/2)$ is bounded by half the variation error in (9), since for nonnegative densities $f,g$ and $r>0$,

$$
\left|\frac{g}{f+g}-\frac r{1+r}\right|(f+g)=\frac{|g-rf|}{1+r}.
$$

Tails are again negligible. The error is bounded by one, so mean square also vanishes. Transfer the result to the original observations by §2, using the same polynomial, with the small Gaussian covariance correction retained. Indeed the posterior error in mixture mean absolute value equals half the variation norm of $(1-q)F_1-qF_0$ for proposed posterior $q$. It changes by $o(1)$ under the endpoint replacements. The two score laws themselves transfer by data processing. This proves the deterministic result.

## 7. Checking the Haar hypotheses

First take $0<c<\infty$ and set $r=k/n$. Write $P=A^\top A$ for the rank $k$ projection in this section. With probability tending to one,

$$
\max _ {i}\Vert P _ {ii}-rI_b\Vert _ {\rm op}\le C_b h,\qquad
\max _ {i\ne l}\Vert P _ {il}\Vert _ {\rm op}\le C_b h,\qquad h=\sqrt{k\log n}/n . \tag{10}
$$

Here the subscripts denote blocks. For each coordinate vector and normalized pairwise sum or difference, its projected squared length is a ratio of independent chi-square sums in the form $U/(U+V)$ with degrees $k,n-k$. The moment generating function $(1-2t)^{-m/2}$ gives deviation probability at most $2e^{-x}$ outside $[m-2\sqrt{mx},m+2\sqrt{mx}+2x]$ for a chi-square with $m$ degrees. Apply with $x=6\log n$ and take a union bound, then polarize. Fixed $b$ costs a fixed factor. Thus $\delta=O(\sqrt r)$.

For any fixed order $j\ge3$ and fixed block tensors $D_i$ with bounded norms,

$$
\left\Vert \sum_i A_i^{\otimes j}D_i\right\Vert ^2
=\sum_i\langle D_i,P _ {ii}^{\otimes j}D_i\rangle+
\sum _ {i\ne l}\langle D_i,P _ {il}^{\otimes j}D_l\rangle .
$$

The diagonal sum is $r^j\sum_i\Vert D_i\Vert ^2+O(n r^{j-1}h)$. For $j\ge d$ the error is $o(1)$. For $j\ge4$ with $j\ge d$ the off-diagonal sum is $O(n^2 h^j)=o(1)$ at this scale. For $j=d=3$ independently flip the sign of each column block. This preserves Haar law and (10) and multiplies each term by the product of its two signs. Conditional on $A$ the sum has mean zero and variance $O(n^2 h^6)=o(1)$ on (10), since only matched unordered pairs survive. This proves the required estimate in probability for the original Haar law. For $\dot\kappa_j(t)$, uniformity follows by applying the same estimates to finitely many polynomial coefficients in $t$.

Consequently $v_n\to c^d\Vert T\Vert ^2/(b\thinspace d!)$ and (1) holds through the required finite order with probability tending to one, in the sense of convergence in probability of each bound. The deterministic proof applies by subsequence extraction. For $c=0$ couple to a larger projection with any fixed positive normalized dimension, use TV contraction and then let that dimension tend to zero. When $v=0$ use the constant posterior prediction and the zero limiting score, or use the argument above directly for positive $c$.

## 8. What this decides

For $P_0$ the law of $\sqrt{3/8}\thinspace U+\sqrt{5/8}\thinspace G$ and $P_1$ that of $\sqrt{3/8}\thinspace U+\sqrt{5/8}\thinspace V$ in [the countertests](tests.md), the order-four difference is $75/64$. Both laws have strictly positive continuous densities and all moments. At $k\sim n^{3/4}$ the limiting optimal success given by this draft is

$$
\Phi\left(\frac{75}{128\sqrt{24}}\right)=0.5476015711\ldots .
$$

The bound concerns *all* measurable tests of the known projection. This is one proposed proof of the once-open special case within this project. A check of finite coefficients cannot certify the limiting argument. The product derivative and the smoothing representation are the steps that would need replacement for arbitrary dependent inputs.
