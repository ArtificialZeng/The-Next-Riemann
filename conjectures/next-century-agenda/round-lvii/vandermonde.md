# Vandermonde phase hierarchy and discrete-sampling boundaries

**Unconditional integer theorem.** Fix \(d>0\), \(c=\sqrt d\), distinct integer shifts \(h_1,\ldots,h_m\), and an embedding of \(K=\mathbb Q(\sqrt{-d})\). Let \(\ell_N\ge0\) be integer multiples of \(w_K=|\mathcal O_K^\times|\); this ensures the pure angular character on principal ideals is independent of the generator's unit. Write \(\theta_j(n)=\ell_N\arg(n+h_j+ic)\), sample \(N<n\le2N\) with mass \(1/N\), and reduce angles modulo \(2\pi\). In all statements \(N\to\infty\) through integers. The arcsine law is the image of Haar circle probability by \(2\cos\), density \(1/(\pi\sqrt{4-y^2})\) on \((-2,2)\).

## 1. Exact leading coefficients and the full joint limit

For \(a\in\mathbb Z^m\setminus\{0\}\), put \(M_s(a)=\sum_j a_j h_j^s\) and \(t=\min\{s:M_s\ne0\}\). The invertible Vandermonde matrix for \(s=0,\ldots,m-1\) shows \(t\le m-1\). For \(x\) sufficiently large, the absolutely convergent logarithmic expansion gives
\[
\arg(x+h+ic)=c\sum_{s\ge0}P_s(h,d)x^{-s-1},\quad
P_s=\frac{(-1)^s}{s+1}\sum_{j=0}^{\lfloor s/2\rfloor}
\binom{s+1}{2j+1}(-d)^jh^{s-2j}.
\]
Thus the leading coefficient of the degree-\(s\) polynomial \(P_s\) is \((-1)^s\). For \(f_a(x)=\ell\sum_j a_j\arg(x+h_j+ic)\), cancellation of lower moments yields, with any fixed derivative order \(q\ge0\),
\[
f_a^{(q)}(x)=\ell c(-1)^{t+q}M_t(a)(t+1)_q x^{-t-1-q}
+O_{h,d,m,q}(\|a\|_\infty\ell x^{-t-2-q}).
\tag{1}
\]
Here \((t+1)_q=(t+q)!/t!\); termwise differentiation is justified by uniform convergence on every sufficiently far half-line. For positive \(\ell\), relative error is \(O(\|a\|_\infty/N)\) since the nonzero integer \(M_t\) has modulus at least 1.

For a subset of \(r+1\) shifts, set \(D=\operatorname{lcm}_j|\prod_{i\ne j}(h_j-h_i)|\) and \(w_j=D/\prod_{i\ne j}(h_j-h_i)\). Lagrange interpolation of the monomials \(X^s,\ s\le r\), by comparison of the coefficient of \(X^r\), gives \(M_s(w)=0\) for \(s<r\), \(M_r(w)=D\). Consequently
\[
\sum_jw_j\theta_j(n)=(-1)^rD\ell\sqrt d/n^{r+1}+O(\ell/N^{r+2}).
\]
This is an exact coefficient identity with a uniform asymptotic remainder, not an exact finite-\(n\) linear formula with zero remainder.

Let \(L_r=\{a:M_s(a)=0,\ 0\le s<r\}\) and \(H_r=L_r^\perp\subset\mathbb T^m\). The lattice is saturated since it is the kernel of an integer map into a torsion-free group. It has rank \(m-r\); its annihilator is a connected \(r\)-torus (Smith normal form).

**Theorem.**
* If \(\ell=o(N)\), all angles tend uniformly to zero.
* If \(\ell/N\to\beta\), the joint law is the diagonal image of \(U\sim\operatorname{Unif}[1,2]\) by \(\beta c/U\).
* For \(1\le r\le m-1\), if \(\ell/N^r\to\infty\), \(\ell/N^{r+1}\to0\), the joint law tends to Haar on \(H_r\). Every \(r\)-site marginal is independent Haar, but every \((r+1)\)-site marginal has a nontrivial deterministic character relation.
* If \(\ell/N^{r+1}\to\beta>0\), the law tends to
\[
\operatorname{Haar}(H_r)*\operatorname{Law}\!\left(\beta(-1)^r c U^{-r-1}(h_j^r)_{j=1}^m\right).
\tag{2}
\]
Its Fourier moments are zero when \(t<r\), the integral of \(e^{i\beta(-1)^r c M_r(a)u^{-r-1}}\) over \([1,2]\) when \(t=r\), and 1 when \(t>r\). The joint law with \(n/N\) uses the same formula conditional on \(U=u\).
* If \(\ell/N^m\to\infty\) and \(\ell\le N^A\) for some fixed \(A\), the full \(m\)-torus law tends to Haar.

To prove cancellation put \(F=c|M_t|\ell/N^{t+1}\). Equation (1) bounds \(|f_a^{(q)}|\) above and below by constants times \(F/N^q\) uniformly for \(\|a\|_\infty\le H=o(N)\). Apply the classical higher-derivative van der Corput bound in the explicit formulation of [Arias de Reyna, 2407.02094, Theorem §1](https://arxiv.org/html/2407.02094), to \(f_a/(2\pi)\) or its negative:
\[
\left|N^{-1}\sum_{N<n\le2N}e^{if_a(n)}\right|
\ll (F/N^q)^{1/(2^q-2)}+N^{-2/2^q}+F^{-2/2^q},\qquad q\ge3.
\tag{3}
\]
The constants depend on the fixed geometry and derivative order. The same estimates apply on any fixed positive-length subinterval of \([N,2N]\); step-function approximation therefore permits continuous scale tests in \(u\). Choose \(q>A+1\) when \(\ell\le N^A\). If \(F\to\infty\) this proves cancellation; otherwise, in the asserted critical regimes (1) gives uniform convergence of the phase and the remaining Fourier coefficient is computed by Riemann sums. Weyl's criterion gives (2) and the Haar law, since the measure on the right has exactly those moments. On any \(r\)-subset each nonzero character has \(t<r\); the Lagrange relation on any \(r+1\) shows the claimed higher locking. When \(\ell/N^m\to\infty\), \(F\to\infty\) for every nonzero character. See [trace-locking](trace-locking.md) for a separating real Chebyshev observable and proof that finite critical \(\beta\) never gives full product arcsine on the relevant \(r+1\) sites.

## 2. Explicit discrepancy and progression ranges

For the maximum box discrepancy of \(s\)-marginals, \(F\gg\ell/N^s,\ F\ll H\ell/N\), so Erdős–Turán–Koksma and (3) give
\[
D_s\ll H^{-1}+(\log(2H))^s
\left[(H\ell/N^{q+1})^{1/(2^q-2)}
+N^{-2/2^q}+(\ell/N^s)^{-2/2^q}\right].
\tag{4}
\]
This is an actual two-sided growth restriction, not a first derivative test ignoring integer resonances. For \(N^{s+\epsilon}\le\ell\le N^A\), choose \(H=\lfloor N^{1/2}\rfloor,\ q>\max(3,A+1)\); a fixed positive power saving follows. Qualitative convergence for arbitrarily slow divergent \(\ell/N^s\) follows directly modewise or by letting \(H\) grow slowly. One can use a fixed high derivative order for all modes in this bounded power window.

On an arithmetic progression \(n\equiv a_0\bmod b\) with \(J\asymp N/b\) samples, the phase after reparametrization has derivative order \(q\) comparable to \(F/J^q\). Replace \(N\) by \(J\) in the first two terms of (3), retaining \(F\) unchanged. For fixed \(A,\epsilon>0,\ b\le N^{1-\epsilon}\), a sufficiently large fixed \(q>(A+1)/\epsilon\) proves the same qualitative phase laws uniformly in the residue if the lower-scale condition holds. At critical scales the mesh is \(b/N=o(1)\). For full joint residue/angle laws, compare each conditional angular law to its reference before averaging the periodic marks. Power-margin estimates and sufficiently slow Fourier cutoffs give power-saving conditional angular discrepancy. No uniform estimate follows when only boundedly many points of a residue class are observed.

## 3. Two different aliasing mechanisms

**Local rational step, not macroscopic failure.** Let \(u_0\in(1,2)\), \(n_0=\lfloor u_0N\rfloor\), \(\ell=\beta N^2+O(w_K)\) rounded to a permitted weight, and choose \(\beta c/u_0^2=2\pi a/b\) with positive integers \(a,b\). Direct differentiation gives uniformly for \(|j|=o(\sqrt N)\),
\[
\theta_h(n_0+j)=\theta_h(n_0)-2\pi aj/b+O((|j|+j^2)/N).
\]
Indeed \(\theta'_h=-\ell c/((x+h)^2+c^2)\) and \(\theta''_h=O(N^{-1})\). The absolute \(b\)-th Fourier moment on every such short window tends to 1, although full macroscopic one-point equidistribution holds by (3). Thus rational slope at a single point is not a failure of the full dyadic theorem; it is a sharp warning about moving windows.

**No unrestricted high-weight theorem.** Apply the simultaneous Dirichlet pigeonhole argument to the finite \(mN\)-vector of \(w_K\arg(n+h_j+ic)/(2\pi)\), after multiplying by any integer \(L_N\). Dividing the unit cube into \(Q_N^{mN}\) small boxes gives a multiplier \(1\le q_N\le Q_N^{mN}\) with every coordinate of \(q_NL_N\) times the vector within \(1/Q_N\) of an integer. For \(\ell_N=w_KL_Nq_N\) and \(Q_N\to\infty\), all empirical angles converge to zero, even if \(L_N\) is superpolynomial. This is a genuine joint counterexample to unrestricted \(\ell\gg N^m\), independently of primality. It is not a proof of a sharp boundary for every possible superpolynomial sequence.

## 4. General affine elements

If \(a_j\ne0,\ \alpha_j=a_jn+b_j\), subtracting the constant phase \(\ell\arg a_j\) leaves \(\ell\operatorname{Im}\log(1+z_j/n)\), \(z_j=b_j/a_j\). Its series is \(\ell\sum_{s\ge1}(-1)^{s-1}\operatorname{Im}(z_j^s)/(s n^s)\). The first coefficient is \(\operatorname{Im}(b_j/a_j)\). The common-\(c\) Vandermonde theorem applies when \(z_j=h_j+ic\) with common nonzero \(c\) and distinct real shifts; it does not hold for all linear elements in one field. Conjugate ratios lock exactly, real ratios have constant centered angle, differing imaginary directions require their actual moment matrix. See [cross-field](cross-field.md) for the sharp general pole order and independent-weight classification. Removing the deterministic rotation is mathematically necessary for convergence if its phase moves with \(\ell\).

The verifier checks exact coefficients, derivatives, divided differences and finite rational pigeonhole certificates; no finite experiment proves a Weyl limit.

