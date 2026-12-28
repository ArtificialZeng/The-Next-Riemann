# Observable locking: real CM traces do not forget the Vandermonde hierarchy

This note upgrades a relation between oriented unit-circle phases into a separating statistic of the **real** unitary CM trace marks. It is entirely on integer samples, not a theorem on prime values.

Let \(h_0,\ldots,h_r\) be distinct integers and \(r\ge1\). Define
\[
v_j=1/\prod_{i\ne j}(h_j-h_i),\qquad
D=\operatorname{lcm}_j |1/v_j|,\qquad w_j=Dv_j.
\]
All \(w_j\) are nonzero integers, \(\sum_j w_jh_j^s=0\) for \(0\le s<r\), and \(\sum_jw_jh_j^r=D\). Dividing by their positive gcd makes the relation primitive; below we permit the original \(w\). The Vandermonde matrix of moments \(s=0,\ldots,r-1\) has rank \(r\), so its real nullspace is exactly the line \(\mathbb R w\).

Write \(Y_j=2\cos\theta_j\), \(T_a(\cos x)=\cos(ax)\) for the Chebyshev polynomial, and define the bounded observable
\[
F_b(Y)=\prod_{j=0}^r T_{b|w_j|}(Y_j/2),\qquad b\in\mathbb Z_{\ge1}.
\]

**Theorem.** In the same-field window \(\ell/N^r\to\infty,\ \ell/N^{r+1}\to0\), every \(r\)-trace marginal is the product arcsine law in the limit, yet
\[
\lim_{N\to\infty}\mathbb E_NF_b(Y)=2^{-r}.
\]
At the critical window \(\ell/N^{r+1}\to\beta>0\), its limit is
\[
2^{-r}\int_1^2\cos\big(b(-1)^rD\beta\sqrt d/u^{r+1}\big)\,du.
\]
For each fixed finite \(\beta>0\) at least one \(b\) yields a nonzero value. Thus full decorrelation of **real traces**, not merely oriented angles, does not occur at finite critical weight. These limits are unconditional for the all-integer sample, using the derivative estimates in the companion hierarchy theorem.

**Proof.** Expand the product of cosines as \(2^{-(r+1)}\sum_{\varepsilon\in\{\pm1\}^{r+1}} e^{ib\sum_j\varepsilon_j|w_j|\theta_j}\). The only sign vectors for which all first \(r\) moment coefficients vanish are the signs of \(w\) and their negatives: there are exactly two because the real nullspace is a line and every coordinate is nonzero. The other terms tend to zero by the derivative estimate. The two surviving terms are complex conjugates; their leading phase is \(b(-1)^rD\ell\sqrt d/n^{r+1}\), with uniform remainder \(O(\ell/N^{r+2})\). Riemann summation proves both formulas. Under independent arcsine marginals each nonconstant Chebyshev factor has mean zero, so the product has mean zero. Hence the displayed statistic is a genuine mixed-sector obstruction.

For the last claim put \(A=D\beta\sqrt d>0\) and \(s=r+1\). The variable \(A/U^s\), \(U\) uniform on \([1,2]\), has density \(A^{1/s} v^{-1-1/s}/s\) on \([A/2^s,A]\). To take its cosine Fourier coefficients, first symmetrize under \(v\mapsto-v\), then wrap modulo \(2\pi\). The resulting absolutely continuous circle measure has a density which is, on every open arc missing the finite set of wrapped endpoints, a sum of finitely many positive multiples of \(|v+2\pi k|^{-1-1/s}\), with no singularity inside the arc. Each active summand has strictly positive second derivative there. Since total mass is one, some arc has an active summand, so this density cannot be constant. If all cosine coefficients vanished then the symmetrized circle law would be Haar, contradiction by uniqueness of Fourier series for finite measures. This avoids any assumption that a particular first cosine remains nonzero for every \(\beta\). ∎

A sanity check: for \(r=1\), \(h_0=0,h_1=1\), \(w=(-1,1)\). At the first superlinear window \(\mathbb E(Y_0Y_1)\to2\), even though both single marginals are arcsine. For \(r=2\), \((h_0,h_1,h_2)=(0,1,2)\), \(w=(1,-2,1)\) is primitive (D=2); the first nontrivial third mixed observable is \(\mathbb E[Y_0(Y_1^2/2-1)Y_2]/4\to1/4\). Neither single nor pair tests see it. For equispaced \(r+1\) shifts the primitive relation is the order-r binomial finite difference.

## A uniform cutoff estimate (same-field case)

Let \(m\) shifts be fixed, \(\epsilon>0\), \(N^{r+\epsilon}\le\ell\le N^{r+1-\epsilon}\), and test only a fixed \(r\)-subset. For \(0<\|a\|_\infty\le H=N^\delta\), \(0<\delta<\min(1,\epsilon)/4\), the leading nonzero moment \(M_t=\sum_j a_jh_j^t\) is an integer of absolute value at least 1. In the differentiated power series the error relative to this leading term is \(O_{d,h,q}(H/N)\); this follows from absolute convergence of the series in \(1/x\) on \(x\ge N\) and fixed derivative order \(q\). Consequently all \(q\)-th derivatives have a fixed sign and size comparable to \(F N^{-q}\), where \(F=|M_t|\sqrt d\ell N^{-t-1}\). For such modes \(F\gg N^\epsilon\) and \(F\ll N^{r+1+\delta}\). Fix integer \(q\ge r+3\). The classical van der Corput derivative estimate (explicit form in [Arias de Reyna 2024](https://arxiv.org/html/2407.02094), Theorem at §1) gives
\[
|S_a|/N\ll N^{-\eta_0},\qquad
\eta_0=\min\{(q-r-1-\delta)/(2^q-2),\;2/2^q,\;2\epsilon/2^q\}>0.
\]
Here \(S_a=\sum_{N\le n<2N}e^{i\sum a_j\theta_j(n)}\). On the \(r\)-torus the classical Erdős–Turán–Koksma inequality then gives rectangular discrepancy
\[
D_{\rm rect}\ll H^{-1}+N^{-\eta_0}(1+\log H)^r.
\]
This uses the summability weight \(\prod_j\max(1,|a_j|)^{-1}\). Arcsine rectangles pull back under \(2\cos\) to unions of at most \(2^r\) boxes, so the same estimate up to a fixed factor applies there. The proof extends to \(m\)-site full decorrelation when \(N^{m+\epsilon}\le\ell\le N^A\) by choosing \(q>A+\delta+1\). It does not make a uniform claim at logarithmically narrow transition edges or for unbounded polynomial exponents.

## Exact supporting verification

The companion standard-library script checks the null relations, sign-vector uniqueness, primitive equispaced weights, and the exact finite Laurent coefficients of products of Chebyshev factors under the subtorus Fourier functional. These are algebraic supporting checks; asymptotic cancellation uses the proof, not numerical plots.

