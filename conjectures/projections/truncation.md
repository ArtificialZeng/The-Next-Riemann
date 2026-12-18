# A truncated second moment handles exponential tails

**Extension of the [matrix argument](optimality.md), proof draft.** Let $n=bN$ with fixed block dimension $b$. Against the standard Gaussian take $N$ independent copies of a fixed isotropic law $P$ on $\mathbb R^b$ with a bounded Lebesgue density, a finite exponential moment of the norm and a finite Poincaré constant. Suppose the first non-Gaussian moment is of fixed order $d\ge3$ and write $T_b$ for the difference at that order. Then the prediction of [05](05-decision.md) holds with $\rho=\Vert T_b\Vert ^2/b$. In particular this argument covers centered exponentials. The original likelihood need not have a finite second moment. We only take a second moment after restricting the alternative to a set of probability tending to one. This argument does not compare two arbitrary non-Gaussian block laws sharing lower-order non-Gaussian moments.

## 1. Cut the sample space before projecting

Use the original alternative without renormalization, restricted to

$$
\mathcal A=\big\lbrace |X|^2\le(1+\varepsilon_n)n,\quad
  \max _ {i\le N}|X_i|\le R_n\big\rbrace ,\qquad
\varepsilon_n=n^{-1/4},\quad R_n=C\log n ,
$$

where $X_i$ are blocks. Choose $C$ large enough that removal beyond $R_n$ in one block changes each moment up to order $4d+4$ by at most $O(n^{-10})$. Then $\Pr(\mathcal A)\to1$ by independence, finite fourth moments and the exponential tail. The restricted likelihood relative to the full Gaussian belongs to $L^2$ for each $n$ by bounded density and compact support. Its projected likelihood will be denoted by $\widetilde L$.

It suffices to prove

$$
\limsup_n\mathbb E_0\widetilde L^2\le\exp(c^d\rho/d!). \tag{T}
$$

In §5 of [the matrix argument](optimality.md), replace $L$ by $\widetilde L$ in the squared error, taking a limsup. The mixed expectation against any fixed bounded function of the score changes by $o(1)$, and the original and restricted projected likelihoods differ in $L^1$ by the removed mass. Thus the same conclusion follows. If $c=0$, use (T) and $\mathbb E_0\widetilde L\to1$. For bounded $k$ enlarge the projection below threshold. Hence take $k\to\infty$, $k=O(n^{1-1/d})$.

## 2. A positive majorant for the two-copy kernel

Use (3)–(4) in [the matrix argument](optimality.md) with

```math
B=\begin{pmatrix}a&t\\t&h\end{pmatrix},\quad
D=(1+a)(1-h)+t^2,\quad
q=a+\frac{t^2}{1-h},\quad p=h-\frac{t^2}{1+a}.
```

Here $0<q<1$, $h/2\le p\le h$, $1-p\le2(1-h)$. These follow from $t^2<ah$ and $t^2<(1-a)(1-h)$. In particular $\det(I-B)=(1-q)(1-h)$ and $D=(1+q)(1-h)$.

Let $m _ {\mathcal A}(B)$ denote the expected squared modulus of the restricted transform under $n$ independent Gaussian pairs of covariance $B$. Write $X,X'$ for independent unrestricted alternative samples. Completing the real Gaussian integral in the transform and its conjugate, the integrand on $\mathcal A\times\mathcal A$ has modulus

$$
K_B(X,X')=D^{-n/2}\exp\left(
 \frac{q}{1+q}\frac{|X+X'|^2}{4}
 -\frac{p}{1-p}\frac{|X-X'|^2}{4}\right). \tag{1}
$$

Indeed the tilt is $((X+X')/\sqrt2,i(X-X')/\sqrt2)$ per pair with quadratic correction $\mathrm{diag}(1,-1)$. The entries of the modified covariance $(B^{-1}+\mathrm{diag}(1,-1))^{-1}$ are $q/(1+q),p/(1-p)$ on the diagonal and $t/D$ off it. The omitted imaginary phase is $t(|X|^2-|X'|^2)/(2D)$. Fubini holds for the truncated samples at each $B<I$. The triangle inequality for this positive majorant gives an upper bound. No claim that the phase is always negligible is needed.

## 3. The local integral, with its leading constant

On $\Vert B\Vert \le\eta_n=(\log n)^{-3}$ drop the joint norm constraint **after** taking the modulus. The remaining rectangular block cutoff factors, giving

$$
m _ {\mathcal A}(B)\le M_n(B)^N,
$$

where $M_n$ is the integral of (1) in dimension $b$ with the two block cutoffs, without normalizing. Put $r=(k-3)/(n-6)$, $s=\Vert B-rI\Vert$. We claim uniformly on this small region

$$
M_n(B)=1+\frac{\Vert T_b\Vert ^2}{d!}r^d+
 O\big(s^2+s(r+s)^{d-1}+(r+s)^{d+1}+n^{-10}\big). \tag{2}
$$

To check the phase error, on the cutoff the exponential in (1) is bounded by a constant since $\eta_n R_n^2=o(1)$. The sine averages to zero by exchange of the copies. The inequality $1-\cos z\le z^2/2$ and the fixed fourth moment bound the change by $O(t^2)=O(s^2)$. This step is needed even though the phase vanishes at $rI$.

For the kernel with the phase restored, Taylor expand in $B$ about zero through degree $d$. Along $B\mapsto \lambda B$ the rational entries and determinant factor are regular for $0\le\lambda\le1$. The remainder is bounded by

$$
C_b\Vert B\Vert ^{d+1}(1+|X_1|+|X' _ 1|)^{2d+2}
\exp\lbrace C_b\eta_n(|X_1|^2+|X' _ 1|^2)\rbrace
$$

on the cutoff. This follows by differentiating the Gaussian formula $d+1$ times. The integrated remainder is $O(\Vert B\Vert ^{d+1})$ and the Taylor coefficients may be evaluated with unrestricted block moments at cost $O(n^{-10})$. The formal coefficients of degree $j$ in $B$ are exactly the expectations of terms of total degree $2j$ in the complex transform and its conjugate, by Gaussian moments. This last statement uses only finite Taylor polynomials, so an infinite Gaussian-relative second moment of the unrestricted law causes no interchange of divergent series.

In the transform, terms of degrees $1,\dots,d-1$ vanish. Pure even terms of degree at least four contribute $O(s^2)$ because the complex pseudocovariance is $((a-h)+2it)I_b/2$. The first mixed term is the square of $\langle T_b,z^{\otimes d}\rangle/d!$. At $rI$ its Gaussian integral is $r^d\Vert T_b\Vert ^2/d!$, and moving the matrix costs $O(s(r+s)^{d-1})$ by homogeneity. This proves (2). The rescaling and integrable domination of §4 in [the matrix argument](optimality.md) now apply to the upper bound $M_n(B)^N$, since $N=n/b$ and $\eta_n/r\to\infty$. The local part of (T) has limsup at most $\exp(c^d\rho/d!)$.

## 4. Large matrices, including the singular edges

On the complement of this region keep the joint norm bound. Put

$$
A=\frac q{1+q},\quad B_1=\frac p{1-p},\qquad
\ell(s)=\mathbb E\exp(-s|X_1-X' _ 1|^2/4).
$$

The parallelogram identity and (1) yield

$$
m _ {\mathcal A}(B)\det(I-B)^{n/2}
\le
\left[e^{-\mathrm{atanh}(q)+(1+\varepsilon_n)A}
      \ell(A+B_1)^{1/b}\right]^n. \tag{3}
$$

The expectation in $\ell$ is over a single pair of blocks after discarding the sample indicator on a nonnegative integrand. For $s\le1$ one has $\ell(s)^{1/b}\le e^{-c_b s}$ for some positive constant depending on $P$, by nondegeneracy and the strictly negative derivative at zero. For $s\ge1$ it is bounded by $\min(e^{-c_b},C_b s^{-1/2})$, by monotonicity and the bounded density of the difference.

For precision, these estimates imply a constant $\kappa>0$, depending only on $P,b$, such that for all sufficiently large $n$ and all $0<B<I$ the bracket in (3) is at most

$$
[(1-q)(1-h)]^\kappa .
$$

Here is one way to see uniformity at the corners. Since $A\ge q/2$ and $B_1\ge h/2$, split the log of the $\ell$ factor into two halves and bound each at its own argument using monotonicity. The half at $B_1$ is at most $-\kappa_1\log(1/(1-h))$ using $1-p\le2(1-h)$ at the upper endpoint, the small $s$ estimate at zero, and compactness in between. For the other half use $\mathrm{atanh}(q)\ge q\ge A$. The small $s$ bound absorbs $\varepsilon_n A$ uniformly and supplies a strictly negative multiple of $q$. As $q\uparrow1$, the remaining $-\mathrm{atanh}(q)+A$ supplies a negative multiple of $\log(1/(1-q))$. Combining the bounds proves the assertion.

Consequently $m _ {\mathcal A}(B)w _ {n,k}(B)\le\det(I-B)^{\kappa n-(k+3)/2}$ for large $k$. When $\Vert B\Vert \ge\eta_n$, this is at most $\exp(-\kappa n\eta_n/2)$ eventually. The full normalizing integral of $w _ {n,k}$ is at least $\exp[-O(k\log(n/k)+k+\log n)]$ by the local rescaling at $rI$. Since $k=O(n^{1-1/d})$ the tail divided by this integral vanishes. This proves (T).

## 5. A check on the scope

The proof works for a fixed block size, including dependence inside a block. Its analytic constants, tail estimates and factorization need not persist for one block of dimension $n$. For a general pair with substantial common non-Gaussian lower cumulants, taking the full Gaussian as a reference can itself cost diverging information. These are two independent missing steps toward the proposed universal law.

[Checks](verify.py) · [record](checks.txt)
