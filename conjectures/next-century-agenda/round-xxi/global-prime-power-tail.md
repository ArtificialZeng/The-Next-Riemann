# Global prime-power tail abscissae recover the exact worst local Ramanujan exponent

Round XXI selected the automorphic direction for its closest structural fit to UFZT. The resulting global criterion is rigorous but is equivalent to a local size assertion, not a new independent conjecture. The examples include globally continued L-functions, not only isolated Satake multisets.

## 1. The canonical global tail

Let S be a finite excluded set of bad primes of a finite-degree Euler product over Q, and set r as a uniform bound on the number of unramified roots α_{p,j}≠0. Suppose the uniform exponent
\[
 A=\sup_{p\notin S}\frac{\log\max_j|\alpha_{p,j}|}{\log p}
\]
is finite. Set \(s_{p,k}=\sum_j\alpha_{p,j}^k\) and for m≥1 define the prime-power-tail pressure
\[
 R_m(σ)=\sum_{p\notin S}\sum_{k\ge m}
 \frac{|s_{p,k}|^2}{k^2p^{2kσ}},\qquad
 σ_m=\inf\{σ\in\mathbb R:R_m(σ)<\infty\}.
\]
For σ>A+1 it has a global vertical-mean interpretation:
\[
 R_m(σ)=\lim_{T\to\infty}\frac1T\int_0^T
 \left|\sum_{p\notin S}\sum_{k\ge m}
       \frac{s_{p,k}}{k p^{k(σ+it)}}\right|^2dt.
\]
This follows from absolute uniform convergence and elementary orthogonality of distinct frequencies k log p (unique factorization). In the half-plane of absolute convergence the function inside the mean is log L^S minus its first m−1 prime-power layers. The sum definition, rather than analytic continuation of the mean, is normative outside that half-plane. Equivalently it is the squared norm of this coefficient-tail in the Dirichlet-series Hilbert space. No assertion about representing pointwise log L in a zero-containing region is made.

**Theorem.** For every m≥1,
\[
 A\le σ_m\le A+\frac1{2m},\qquad
 \boxed{\lim_{m\to\infty}σ_m=A.}
\]
Thus each global tail abscissa detects the worst local exponent to error at most 1/(2m); no exceptional prime can be hidden by averaging over the other primes.

Proof of the lower bound: fix p and let ρ=max|α_{p,j}|. Its ordinary generating function
\[
 \sum_{k\ge1}s_{p,k}z^k=\sum_j\frac{\alpha_{p,j} z}{1-\alpha_{p,j}z}
\]
has radius exactly 1/ρ. At a reciprocal root the summands associated to that root have positive integral multiplicity, and the other distinct roots are regular there; the pole cannot cancel. Cauchy–Hadamard gives limsup |s_{p,k}|^{1/k}=ρ. If σ<log_pρ, even terms of the fixed-p nonnegative tail fail to tend to zero along a subsequence. Since m removes only finitely many terms for each fixed p, σ_m≥log_pρ for every p, proving lower bound even when the supremum is not attained.

For the upper bound, |s_{p,k}|≤r p^{Ak}. With τ=σ−A>1/(2m),
\[
 R_m(σ)\le r^2\sum_{p\notin S}\sum_{k\ge m}p^{-2kτ}
 \le\frac{r^2}{1-2^{-2τ}}\sum_p p^{-2mτ}<\infty.
\]
This proves the inequality, and the monotone limit follows (the positive tails decrease with m). QED.

For normalized unitary unramified automorphic parameters, reciprocal-conjugate invariance implies A≥0. Hence generalized Ramanujan at **every** good prime is equivalent to lim σ_m=0, or equally to σ_m≤1/(2m) for all m. The conclusion concerns only the good primes in the product; no ramified or archimedean assertion follows. This is a complete conditional implication but also an equivalence. To promote it to a new flagship would require an independent analytic mechanism forcing this acceleration of abscissae, rather than simply conjecturing the conclusion in global language.

## 2. Two exact global calibrations

1. For L(s,χ) with a primitive Dirichlet character, |s_{p,k}|=1 at all good primes. The k=m term diverges for σ≤1/(2m) by divergence of Σ_p1/p and comparison, and the theorem proves convergence for larger σ. Thus σ_m=1/(2m) exactly. The same example shows the universal error 1/(2m) cannot be improved without extra assumptions.

2. Fix a real primitive nonprincipal Dirichlet character χ and 0<a<1/2. Consider the globally defined shifted product
\[
 L_a(s)=L(s+a,χ)L(s-a,χ).
\]
The completed product is entire of finite order and satisfies the functional equation centered at 1/2 by the classical Dirichlet equations with shifts interchanged. At good primes the roots are χ(p)p^{±a}, a reciprocal-conjugate pair. This is the standard isobaric shifted pair, **not** a cuspidal counterexample to generalized Ramanujan. Its local s_{p,k}=χ(p)^k(p^{ak}+p^{-ak}); the k=m series diverges at σ≤a+1/(2m), and the general upper bound applies. So
\[
 σ_m=a+1/(2m)
\]
exactly. Entireness, the functional equation, finite-degree local factors and the usual basic local unitarity symmetry cannot by themselves force lim σ_m=0. A genuine cusp-specific mechanism is essential.

There is a related limit-order trap. A finite prime range can look tempered for arbitrarily many low moments near a complementary-series collision; the Round XIX Vandermonde inertia test explains the local finite-rank threshold. The new all-prime tail abscissa instead includes every high prime-power layer, and no local growth can disappear in it. However a uniform bound for each **fixed k** at the critical σ=1/2 (even after multiplying coefficients by powers of log p) is not enough to control the sum over k at arbitrarily small σ. The shifted product with 0<a<1/4 already satisfies
\[
 \sum_{p\notin S}|s_{p,k}|^2(\log p)^2/p^k<\infty
 \quad\text{for every fixed }k\ge2,
\]
because k(1−2a)>1; yet lim σ_m=a>0. This illustrates explicitly, globally, why a Rudnick–Sarnak Hypothesis H-type estimate is not Ramanujan (and again does not claim a genuine cuspidal violation).

## 3. Literature firewall and decision

The layered prime-power sums are closely related to [Rudnick–Sarnak Hypothesis H](https://link.springer.com/article/10.1007/s00208-024-02892-y); the cited modern work gives its usual fixed-k formulation. A 2025 preprint [On Hypothesis H of Rudnick and Sarnak](https://arxiv.org/abs/2507.20653) claims much more general progress with a power sieve; this audit neither relies on nor verifies those claims. [Triple product L-functions and the Ramanujan conjecture](https://arxiv.org/abs/2509.14381) supplies a different, explicitly conditional Ramanujan mechanism from expected analytic properties of triple products; it is not our new theorem. The [2026 ICM report on automorphic density](https://epubs.siam.org/doi/full/10.1137/25M1794905) and [September 2026 full-level Ramanujan–Arthur report](https://github.com/openai/math/tree/main/preprints/Ramanujan-Arthur-Decompositions-of-Cuspidal-Functions-at-Full-Finite-Level-September-24-2026) also emphasize that the relevant hard step is genuinely global. These are boundaries for novelty, not proof inputs.

Result: the exact tail identity is a compact global diagnostic with saturating families and an explicit obstruction to using fixed-layer sums or basic global functional equations as a replacement for new cuspidal control. It is not a proof of Ramanujan, GRH, Langlands functoriality or BSD; neither does it warrant an independent SSS* nomination. The other suggested routes did not reveal an equally well-grounded new mechanism in the time allotted and are not advanced as speculative flagship claims.
