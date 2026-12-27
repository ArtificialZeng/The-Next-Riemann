# Uniform Factorization Zero-Free Tube (UFZT)

**Original research conjecture and conditional theorems, 27 December 2026.** One new research nomination on the provisional SSS* impact track, not a proof of the conjecture or a certified Millennium-scale achievement. The named consequences are the full affine Dickson prime-pattern conjecture and the asymptotic (all sufficiently large even integers) binary Goldbach conjecture, with correct logarithmic counting exponents and new joint conditional distribution predictions. No exact Hardy–Littlewood constants, GRH, or unconditional new prime-pattern theorem are claimed.

## Abstract

For a finite admissible system of affine integer forms on a macroscopic interval, place one complex fugacity on the number of distinct prime factors of each value, minus one. The resulting polynomial has nonnegative coefficients, and its zero divisor is canonical under permutation of the forms. We conjecture a uniform complex zero-free tube around the full physical activity cube, including its zero-activity corner, even when intercepts vary at the scale of the interval. All local congruence factors have this property unconditionally. The missing global step is a single analytic rigidity assertion, not a conjectured prime-count asymptotic. We prove, from first principles, that its consequence is much stronger than mere nonzero constant coefficient: the entire normalized holomorphic pressure converges to the additive Poisson pressure. The key input on the positive-activity side is an elementary, uniformly controlled truncated divisor expansion, with no sieve or distribution theorem used as a black box. Analytic continuation then reaches the rare-event boundary. This yields simultaneous prime counts \(X(\log X)^{-k+o(1)}\) in the stated macroscopic regime, including fixed affine patterns and centered Goldbach representations, and joint Gaussian fluctuations of the remaining factor counts conditional on selected forms being prime.

## 1. Definition and single core conjecture

Fix integers \(k,A\ge1\) and constants \(0<c<C<\infty\). For real scale \(X\to\infty\), let \(I=I_X\) be a finite interval of consecutive integers of size \(M\ge cX\), and
\[
 L_i(n)=a_i n+b_i,\qquad 1\le |a_i|\le A,\quad a_i,b_i\in\mathbb Z,
 \quad cX\le L_i(n)\le CX\quad(n\in I,\ 1\le i\le k).
\]
Allow both slope signs and unbounded intercepts compatible with these inequalities. The forms are distinct as functions. Admissibility means that for every prime \(p\) there is a residue \(n\bmod p\) with no \(L_i(n)\equiv0\bmod p\). It implies each form is primitive. Two proportional primitive forms would be equal up to sign, and positivity excludes the negative sign; thus distinct forms are pairwise nonproportional. Also \(M=O_C(X)\) by injectivity of any form.

Let \(\omega(m)\) count **distinct** prime divisors, not multiplicities. All values exceed 1 for sufficiently large \(X\). Put
\[
 Z_{X,\mathcal L}(\mathbf z)
 =\frac1M\sum_{n\in I}\prod_{i=1}^k z_i^{\omega(L_i(n))-1},
 \qquad Z_{X,\mathcal L}(\mathbf 1)=1 .
\]
Use \(0^0=1\), the ordinary polynomial convention. Using distinct factors simplifies local contributions; prime powers at zero activity will be removed rigorously, not silently identified with primes. The coefficients give a probability measure on the joint factorization-count lattice. The coordinatewise activities come from the multiplicative prime-support statistic, not a fitted test function. The zero divisor, equivalently the positive closed integration current \(dd^c\log|Z|\) with the usual Poincaré–Lelong normalization, is independent of polynomial scaling and is transported by permuting forms. This is a finite-dimensional complex geometric object associated with a positive arithmetic measure.

**Conjecture (UFZT).** For each fixed \(k,A,c,C\) there exist \(\delta>0\) and \(X_0<\infty\), depending only on these constants, such that for every \(X\ge X_0\) and every admissible system above,
\[
 \boxed{\quad Z_{X,\mathcal L}(\mathbf z)\ne0
 \quad\text{whenever}\quad
 \max_i\operatorname{dist}(z_i,[0,1])<\delta.\quad}
\]
In particular the tube is uniform in the intercepts, the position of \(I\) and all congruence collisions at finitely many primes. The zero-free property is qualitative, not a postulated count or a quantitative Hardy–Littlewood remainder. The physical cube includes zero; the complex thickness is essential. The statement permits fixed \(k\) arbitrary but does not ask for a width independent of \(k\).

Equivalent geometric language: the zero divisor has no support in a uniform complex neighborhood of the activity cube for all sufficiently large scales. This does not assert all zeros lie on a line, real stability, or any particular limiting zero measure outside the tube.

## 2. Main unconditional input: the positive-fugacity pressure

We prove the asymptotic logarithmic moment on a real open cube above 1 uniformly in the affine systems. This input, not a prime-pair asymptotic, is accessible to positive subset expansions.

**Lemma 1 (elementary prime sums).** As \(y\to\infty\),
\[
 \sum_{p\le y}\frac1p=\log\log y+O(1),\qquad
 \sum_{p\le y}\frac{\log p}{p}\le 2\log y
\]
(for the second bound replace \(y\) by an integer or enlarge the absolute constant for nonintegral small \(y\)).
Proof: for integer \(y\), the second bound follows from
\(\log(y!)\ge\sum_{p\le y}\lfloor y/p\rfloor\log p\ge(y/2)\sum_{p\le y}(\log p)/p\).
For real \(y\ge2\), directly use \(\lfloor y/p\rfloor\ge y/(2p)\) and \(\log(\lfloor y\rfloor!)\le y\log y\).
Put \(s=1+1/\log y\). The absolutely convergent Euler product from unique factorization gives \(\log\zeta(s)=\sum_p p^{-s}+O(1)\), since the sum of powers of order at least two is uniformly bounded. Integral comparison of \(\zeta(s)\) gives \(\log\zeta(s)=\log\log y+O(1)\). For \(p\le y\), the difference between \(1/p\) and \(p^{-s}\) has sum bounded by \((\log y)^{-1}\sum_{p\le y}\log p/p\le2\). For \(y^j<p\le y^{j+1}\), \(j\ge1\), the sum of \(1/p\) is at most \(2(j+1)/j\), by the second bound at \(y^{j+1}\); multiplication by \(p^{1-s}\le e^{-j}\) makes the tail summable. This proves the first estimate. No prime number theorem is needed.

**Lemma 2 (positive cube pressure).** Fix \(\eta=1/(16k)\). Uniformly over admissible distinct forms in the stated regime and \(1\le t_i\le1+\eta\),
\[
 \log Z_{X,\mathcal L}(\mathbf t)
 =\left(\sum_i(t_i-1)\right)\log\log X+
 O_{k,A,c,C}(1+\log\log\log X).
 \tag{2.1}
\]
All constants may be enlarged for small \(X\) where iterated logs are undefined.

Proof. Write \(u_i=t_i-1\). For a fixed \(n\), expand
\(\prod_i t_i^{\omega(L_i(n))}\)
by selecting any subset of the labelled prime occurrences \((p,i)\) with \(p\mid L_i(n)\), assigning inclusion weight \(u_i\). No high-power valuation is used. For the selected labels let \(D\) be the squarefree product of the distinct selected primes. Normalize the weights by the full product; each available label is independently selected with probability \(u_i/(1+u_i)\le\eta\). Hence
\[
 \mathbb E_{\rm select}\log D
 \le \eta\sum_i\sum_{p\mid L_i(n)}\log p
 \le\eta k\log(CX)\le\tfrac18\log X
\]
for all sufficiently large \(X\). Set \(Y=X^{1/2}\). Markov's inequality says the mass with \(D\le Y\) is at least \(3/4\); in particular it is at least half. Denote the truncated sum of weights by \(T(n)\). Pointwise,
\[
 T(n)\le \prod_i t_i^{\omega(L_i(n))}\le2T(n).
 \tag{2.2}
\]
This is the decisive positive truncation: no need to expand all divisors of size larger than the input interval, even in the presence of large prime factors.

For prime \(p\), put
\[
 w_p(\mathbf t)=
 \sum_{\substack{\varnothing\ne S\subseteq[k]\\
 \exists r\bmod p:\ L_i(r)\equiv0\ (i\in S)}}
 \prod_{i\in S} u_i .
\]
Every compatible nonempty \(S\) specifies exactly one residue mod \(p\). Indeed if \(p\mid a_i\), primitivity gives \(p\nmid b_i\), so that index cannot occur; otherwise the root is unique. Thus \(0\le w_p\le\prod_i(1+u_i)-1<1\). For squarefree \(D\) define \(w(D)=\prod_{p\mid D}w_p\), with \(w(1)=1\). The Chinese remainder theorem for every choice of the compatible sets gives a single residue modulo \(D\); in a consecutive interval of size \(M\) its probability differs from \(1/D\) by at most \(1/M\). Therefore
\[
 \left|\mathbb E_{n\in I}T(n)-\sum_{D\le Y}^{\rm sf}\frac{w(D)}D\right|
 \le M^{-1}\sum_{D\le Y}^{\rm sf} w(D)
 \le\frac YM\prod_{p\le Y}(1+w_p/p).
 \tag{2.3}
\]
The last bound follows from \(w(D)\le Yw(D)/D\) and positivity. Here and below the superscript sf means squarefree. This handles nonconstant interval origins and all intercepts uniformly.

Write \(B=\prod_i |a_i|\prod_{i<j}|a_i b_j-a_j b_i|\), a positive integer. Distinct primitive positive forms give nonzero determinants. At any \(n_0\in I\), \(a_i b_j-a_j b_i=a_iL_j(n_0)-a_jL_i(n_0)\), so \(B\le A^k(2ACX)^{k(k-1)/2}\), even if the raw intercepts are huge due to a translated interval. For \(p\nmid B\), the roots are distinct and present, so \(w_p=S_0:=\sum_i u_i\). The exceptional harmonic sum is
\[
 \sum_{p\mid B}p^{-1}
 \le O(1+\log\log\log X)
\]
by Lemma 1 up to \((\log X)^2\), and by the crude bound \(\#\{p:p\mid B\}=O_k(1+\log X)\) above that cutoff. Consequently, for every fixed \(a>0\),
\[
 \log\prod_{p\le X^a}(1+w_p/p)
 =S_0\log\log X+O_{k,A,c,C,a}(1+\log\log\log X).
 \tag{2.4}
\]
The log expansion error is \(O(\sum p^{-2})\); good primes contribute \(S_0/p\) and bad primes have uniformly bounded error times \(p^{-1}\).

For the lower bound on the sum in (2.3), take \(y=X^{1/16}\). In the product \(\prod_{p\le y}(1+w_p/p)\) view the prime selection as independent Bernoulli with probabilities \(w_p/(p+w_p)\le1/p\). Its \(\mathbb E\log D\le2\log y=(1/8)\log X\). Thus retaining only \(D\le Y\) keeps at least half this product, and
\[
 \tfrac12\prod_{p\le y}(1+w_p/p)\le
 \sum_{D\le Y}^{\rm sf}\frac{w(D)}D
 \le \prod_{p\le Y}(1+w_p/p).
 \tag{2.5}
\]
By (2.4) the error in (2.3) is \(O(X^{-1/2}(\log X)^{O(1)})\), negligible compared with the lower bound; in fact the lower bound is at least \(1/2\). Equations (2.2)–(2.5) give the same log estimates for the full average. Multiplying by \(\prod_i t_i^{-1}\), a bounded factor, proves (2.1). QED.

This argument only covers a real cube slightly above 1. It gives no automatic estimate near the zero-activity boundary, where signed expansions encounter precisely the prime-sieve parity obstruction. It is important not to mistake (2.1) for a proof of UFZT. Classical uniform-discriminant estimates already give related positive real moment bounds in wider regimes (see the literature section); the short elementary proof here suffices for the exact conditional reduction, without invoking them.

## 3. Self-contained upward reduction

**Theorem 1 (holomorphic pressure rigidity under UFZT).** If the conjecture holds for the fixed parameters, then on a possibly smaller fixed tube \(\mathcal U\) around \([0,1]^k\),
\[
 \boxed{\qquad
 \frac{\log Z_{X,\mathcal L}(\mathbf z)}{\log\log X}
 \longrightarrow \sum_{i=1}^k(z_i-1)
 \qquad}
 \tag{3.1}
\]
locally uniformly, also uniformly in all the allowed choices of \(I,\mathcal L\). The log is the holomorphic branch with value zero at \(\mathbf1\).

Proof. Choose \(0<r<\min(\delta,\eta)/4\) and let \(\mathcal U=\{\max_i\operatorname{dist}(z_i,[0,1])<r\}\). It is a convex product of convex tubes, and the nonvanishing holomorphic polynomial has a single-valued log on it normalized at \(\mathbf1\). For example, integrate \(dZ/Z\) from the base point; the closed holomorphic one-form has path-independent integral on this simply connected set. Because coefficients are nonnegative and \(|z_i|\le1+r\), we have \(|Z(\mathbf z)|\le Z(1+r,\ldots,1+r)\); (2.1) implies
\[
 \operatorname{Re}g_X(\mathbf z)\le C_0,\qquad
 g_X=\log Z/\log\log X,\qquad g_X(\mathbf1)=0,
 \tag{3.2}
\]
with \(C_0\) independent of the allowed system. Take a constant \(C_1>C_0+1\); \(h_X=C_1-g_X\) has positive real part. We give the needed local normality detail. On any complex disk of radius \(s\) contained in \(\mathcal U\) along a complex line, based at \(w\), the function \((h_X(z)-h_X(w))/(h_X(z)+\overline{h_X(w)})\) maps that disk to the unit disk and vanishes at its center, because both real parts are positive. Schwarz's lemma gives magnitude at most \(1/2\) on the half-radius disk; rearranging yields \(|h_X(z)|\le3|h_X(w)|\). Join \(\mathbf1\) to a point of a fixed compact subset by the straight segment in the convex tube. The union of such segments is compactly contained; a uniform finite chain of half-disks in the line direction therefore bounds \(|h_X|\) and \(|g_X|\) by fixed constants on the compact subset. This proves local boundedness, without any estimate for the imaginary part of an unspecified logarithm.

Montel's theorem (or Cauchy estimates on polydisks and Arzelà–Ascoli exhaustion) gives subsequential compactness of the \(g_X\). Equation (2.1) shows on the real open cube \(1<t_i<1+r/2\) that every subsequential limit equals \(\sum_i(t_i-1)\). Equality on that real cube determines a holomorphic function on the connected product tube: apply the one-variable identity theorem in each coordinate successively, holding the others at those real values, then continue. Thus every subsequence has the same limit. Allowing the interval and forms to change along an arbitrary subsequence proves uniformity over them. QED.

In particular, \(Z\) is positive on the real cube (nonnegative coefficients and no zeros) and its normalized log there is real by continuity from \(\mathbf1\). Hence (3.1) at the corner gives \(Z(\mathbf0)=(\log X)^{-k+o(1)}\).

**Corollary 2 (uniform affine prime patterns, including Dickson and Goldbach).** Under UFZT, 
\[
 \#\{n\in I:\ L_1(n),\ldots,L_k(n)\text{ are all prime}\}
 =X(\log X)^{-k+o(1)}
 \tag{3.3}
\]
uniformly in the stated regime for distinct forms. More precisely it is \(M(\log X)^{-k+o(1)}\).

Proof: \(M Z(\mathbf0)\) counts simultaneous prime powers. For each \(i\), injectivity of \(L_i\) and \(L_i(n)\le CX\) imply that the number with \(L_i(n)=p^j\), \(j\ge2\), is at most \(\sum_{2\le j\le\log_2(CX)}(CX)^{1/j}=O_C(\sqrt X\log X)\). Summing over \(i\) bounds the entire unwanted contribution by \(O_{k,C}(\sqrt X\log X)\), which is negligible relative to \(M(\log X)^{-k+o(1)}\). This uses no prime distribution theorem.

* For **Dickson**, take any fixed admissible distinct affine forms with positive slopes, and \(I=[X,2X]\cap\mathbb Z\) (rounding endpoints harmless). They satisfy the hypotheses for fixed constants; (3.3) tends to infinity. This includes twin primes \((n,n+2)\), Sophie Germain primes \((n,2n+1)\), every admissible fixed prime constellation and the general affine Dickson conjecture. The result gives logarithmic order, not the full Hardy–Littlewood asymptotic constant.
* For **binary Goldbach**, let \(X=N\) range over even integers and \(I=[N/3,2N/3]\cap\mathbb Z\). Use \(L_1(n)=n,L_2(n)=N-n\). The values and interval have fixed positive macroscopic bounds. They are admissible: at \(p=2\) choose \(n\) odd; at \(p\ge3\) at most two residues are forbidden. They are distinct primitive forms. Crucially uniformity in \(b_2=N\) lets (3.3) give \(N(\log N)^{-2+o(1)}\) ordered central prime representations **for every sufficiently large even \(N\)**, not merely almost all \(N\) or a subsequence. This is the asymptotic binary Goldbach conjecture, stronger than mere eventual existence. No effective threshold or proof for all smaller even integers follows from the non-effective UFZT statement. Finite verification must be separate.

Thus the single geometric zero-divisor gap has two independent central arithmetic consequences, through a proof that uses only elementary arithmetic, CRT, positivity and classical complex analysis. No 2025–26 preprint is used as a load-bearing theorem.

**Corollary 3 (mixed rare-event slices and conditional arithmetic CLT).** For any subset \(S\subseteq[k]\), set \(z_i=0\) for \(i\in S\) and \(\mathbf t=(t_j)_{j\notin S}\) in a fixed small positive neighborhood of 1. Equation (3.1) yields
\[
 \frac1M\sum_{\substack{n\in I\\ L_i(n)\ {\rm prime}\ (i\in S)}}
 \prod_{j\notin S} t_j^{\omega(L_j(n))-1}
 =(\log X)^{-|S|+\sum_{j\notin S}(t_j-1)+o(1)}.
 \tag{3.4}
\]
To remove proper powers from the zero-activity slice for these real weights, their total contribution divided by \(M\) is at most \(O(X^{-1/2}\log X)(CX)^{k\log_2(1+r)}\), because \(\omega(m)\le\log_2m\). Our choice \(r<1/(64k)\) makes the resulting power of \(X\) strictly negative, negligible compared to (3.4). All \(t_j>0\) near 1, so the sum is positive for large \(X\).

For an exact probabilistic consequence, first condition on the forms indexed by \(S\) being prime powers. The conditional ordinary generating function of \((\omega(L_j)-1)_{j\notin S}\) is
\(Z(0_S,\mathbf t)/Z(0_S,\mathbf1)\). Its rescaled log tends locally uniformly to \(\sum_{j\notin S}(t_j-1)\). Write \(t_j=e^{s_j}\) near 0. Holomorphic derivatives converge by Cauchy's integral formula; the joint cumulant generating function divided by \(\lambda=\log\log X\) has limit \(\sum_j(e^{s_j}-1)\). Thus mean components are \(\lambda+o(\lambda)\), covariance divided by \(\lambda\) tends to identity, and third derivatives are \(O(\lambda)\) on a fixed smaller neighborhood. Taylor expansion of the logarithmic characteristic function at \(s_j=i v_j/\sqrt\lambda\), with the actual mean subtracted, gives limit \(-\sum_j v_j^2/2\). Lévy's continuity theorem proves independent standard Gaussian fluctuations for the centered scaled vector. Conditioning on primes instead of prime powers changes this tilted measure at \(t=1\) by total variation \(O(\sqrt X\log X)/(M(\log X)^{-|S|+o(1)})\); even after centering by the actual prime-conditional mean, the error in centering is negligible because each variable is bounded by \(O(\log X)\). This adds a conditional joint arithmetic central limit theorem, not a separate hypothesis.

The exact main constants, correlations of order one after subtracting Poisson pressure, and asymptotic Hardy–Littlewood singular series are not claimed. Equation (3.4) and the conditional CLT remain independent predictions even if the existence of all of these prime constellations were proved tomorrow.

**Quantitative fallback (shrinking diagonal tube).** Even a weaker statement would have century-level consequences. Suppose only the diagonal polynomial \(P_X(t)=Z_{X,\mathcal L}(t,\ldots,t)\) is zero-free on \(\operatorname{dist}(t,[0,1])<\delta_X\), uniformly in the affine systems, where \(\delta_X\log\log X\to\infty\); no fixed positive width is assumed. Then its all-prime corner still counts \(X^{1-o(1)}\) tuples uniformly. To see this, shrink \(\delta_X\) to at most \(\eta/4\); the positive cube estimate and nonnegative coefficients give \(P_X(1)=1\) and \(\log |P_X(t)|\le C_0\log\log X\) in this tube. The harmonic function \(u(t)=(C_0+1)\log\log X-\log|P_X(t)|\) is positive. Compare \(u(1)\) to \(u(0)\) by disks of radius \(\delta_X/2\) centered along the real segment, steps at most \(\delta_X/4\); positive harmonic Harnack on a disk gives ratio at most 3. Therefore
\[
 -\log P_X(0)\le 3^{\,\lceil4/\delta_X\rceil+1}(C_0+1)\log\log X
 =(\log X)^{o(1)}=o(\log X).
\]
(The disk Harnack bound follows by comparing the Poisson kernel at center and half-radius.) Thus \(MP_X(0)=X^{1-o(1)}\) and subtracting the \(O(\sqrt X\log X)\) proper powers is still negligible. This supplies a precise weaker research target and retains Dickson and asymptotic Goldbach. It does not yield the correct log exponent or the mixed pressure/CLT, for which the fixed multivariate tube was used. We do not count this weakening as an additional nomination.

## 4. Unconditional nondegenerate calibrations

### A. Correlated local congruence factors: uniform tube, exactly

For any prime \(p\), let
\[
 Q_p(\mathbf z)=p^{-1}\sum_{n\bmod p}\prod_{i:p\mid L_i(n)}z_i.
\]
Unlike the global polynomial there is no minus one in local exponents. \(Q_p\) has positive coefficients summing to 1 and its constant term is \(1-\nu_p/p\) where \(\nu_p\) is the number of forbidden residues. Admissibility and \(\nu_p\le k\) imply \(Q_p(\mathbf x)\ge Q_p(0)\ge1/(k+1)\) on \([0,1]^k\): if \(p\le k\), use \(1/p\); if \(p>k\), use \(1-k/p\). For \(\max_i|z_i-x_i|\le d_k=1/(8k(k+1))\), telescope the difference of every squarefree monomial to obtain
\[
 |Q_p(\mathbf z)-Q_p(\mathbf x)|\le k d_k(1+d_k)^{k-1}<1/(2(k+1)).
\]
This holds uniformly in \(p\), the intercepts, and any overlap of root sets. All local factors are therefore nonzero in the same product tube, unconditionally. For any finite set \(\mathcal P\) of primes, averaging the truncated prime-support polynomial over a complete period \(\prod_{p\in\mathcal P}p\) gives exactly \(\prod_{p\in\mathcal P} Q_p(\mathbf z)\) by CRT and inherits the tube. A concrete **correlated** model is \(n,n+2\): \(Q_2=(1+z_1z_2)/2\) while for odd \(p\), \(Q_p=1-2/p+(z_1+z_2)/p\); the first is not an independent product. If the affine system is fixed and distinct, removing its finite bad primes leaves \(Q_p=1+\sum_i(z_i-1)/p\). Consequently the renormalized local product \(\prod_p Q_p(\mathbf z)(1-1/p)^{\sum_i(z_i-1)}\) converges locally uniformly to a nonzero analytic function on the small tube by the \(O_k(p^{-2})\) log error and the finite nonzero bad factors. This is an exact local model, **not** equality with global finite-interval \(Z\), which couples the large factors through the integer-size constraint. Its success is evidence that local congruence collisions alone do not obstruct UFZT.

### B. Integer one-form global theorem (classical Selberg–Delange calibration)

For \(k=1\) and a fixed modulus \(a=|a_1|\), primitivity means the progression has reduced residue. Classical fixed-progression Selberg–Delange, uniformly for \(z\) in a fixed compact disk around zero containing \([0,1]\), gives
\[
 (\log X)^{1-z} Z_{X,L}(z)\ \longrightarrow\
 \frac{a}{\phi(a)\Gamma(1+z)}
 \prod_{p\mid a}(1-1/p)^z
 \prod_{p\nmid a}(1-1/p)^z\left(1+\frac{z}{p-1}\right).
 \tag{4.1}
\]
This is also valid in a compact disk about \(z=-1\) (use the classical compact-parameter additive-error version of the theorem). For clarity, the Dirichlet series for \(z^{\omega(m)}\) has factors \(1+z/(p^s-1)\); separating \(\zeta(s)^z\) gives the displayed Euler factors at \(s=1\). The principal character contributes \(1/\phi(a)\), and the nonprincipal fixed characters have no \(\zeta(s)^z\) singularity there; the standard Selberg–Delange contour estimate gives their lower-order contribution. Apply the cumulative formula at both endpoints of the macroscopic progression range (logs equal \(\log X+O(1)\), uniformly); the normalized difference gives the factor \(a\). Since the interval values exceed 1, the polynomial for \(z^{\omega}\) is divisible by \(z\); convergence after dividing by \(z\) extends uniformly at zero by Cauchy's formula applied to the difference of analytic functions vanishing at zero. This explains \(\Gamma(1+z)\), and does not require assuming nonvanishing at zero.

The Euler product converges uniformly on compact disks away from its finitely many possible zero factors on each disk, since the \(1/p\) terms cancel. It is nonzero on a fixed tube about \([0,1]\); so is \(1/\Gamma(1+z)\). Compactness and uniform convergence then give actual zero-freeness for each sufficiently large \(X\), uniformly in bounded \(a\), reduced residues, and endpoints as above. In particular UFZT is a true theorem for one factor. This uses a mature classical theorem for a **calibration**, not for the proof of the multi-form conditional consequences. See [Delange conference proceedings](https://bibliotheque.imo.universite-paris-saclay.fr/media/filer_public/f9/21/f921609e-e577-4f85-9530-190733f3039e/colloque-hubert-delange_1982.pdf) and [Fouvry–Tenenbaum, multiplicative functions in large arithmetic progressions](https://tenenb.perso.math.cnrs.fr/PPP/BV.pdf) for the uniform parameter framework; [2025 mod-Poisson interpretation](https://arxiv.org/abs/2501.17535) provides a closely related modern treatment. We claim no originality for the one-form result.

### C. Finite-field geometric calibration by cycle types

A different genuine global model has its own exact zero locus in the limit. Fix \(d\ge2\) and choose a uniformly random monic polynomial of degree \(d\) over \(\mathbb F_q[T]\). Let \(\omega_q(F)\) count distinct monic irreducible factors. Its activity polynomial is \(q^{-d}\sum_F z^{\omega_q(F)-1}\). As \(q\to\infty\) through prime powers,
\[
 q^{-d}\sum_F z^{\omega_q(F)-1}\ \longrightarrow\
 \frac{(z+1)(z+2)\cdots(z+d-1)}{d!}.
 \tag{4.2}
\]
Proof: the number \(I_q(j)\) of monic irreducibles of degree \(j\) equals \(j^{-1}\sum_{e\mid j}\mu(e)q^{j/e}\), by counting elements in finite extensions and Möbius inversion. For any fixed multiplicities \(m_j\) with \(\sum jm_j=d\), the number of squarefree polynomials of that degree pattern is \(\prod_j\binom{I_q(j)}{m_j}\). Divide by \(q^d\); the limit is \(\prod_j(j^{m_j}m_j!)^{-1}\), exactly the cycle-type probability of a uniform permutation on \(d\) letters. Non-squarefree polynomials have probability at most \(\sum_{j\le d/2} I_q(j)q^{-2j}=O_d(1/q)\) by counting multiples of each irreducible square. All degrees and possible exponents are bounded by fixed \(d\), giving uniform polynomial convergence on compact sets. In a permutation, inserting the next element either creates one new cycle (one choice) or inserts into a cycle (the other \(d-1\) choices), so its cycle-count generating polynomial with the first power removed is (4.2). The limit has all zeros at \(-1,-2,\ldots,-d+1\) and is genuinely nonconstant. Thus for \(q\) sufficiently large depending on \(d\), there is a fixed zero-free neighborhood of \([0,1]\), by uniform convergence and compactness. This argument is independent of integer Selberg–Delange and illustrates an arithmetic-geometric cycle mechanism. It does not transfer directly from finite fields to integers or from one polynomial to correlated shifts.

For a **jointly coupled global finite-field model**, fix \(d,k\), take odd prime powers \(q\to\infty\), and let \(h_i\in\mathbb F_q[T]\) be distinct of degree below \(d\), allowed to vary with \(q\). Andrade–Bary-Soroker–Rudnick, [Theorem 1.4 (2015)](https://doi.org/10.1098/rsta.2014.0308), proves joint cycle-type independence in this regime, uniformly over the shifts. Its hypotheses here are exactly fixed degree and arity, distinct lower-degree shifts and (restricting to their odd-characteristic proved setting) large \(q\). Apply it to the finitely many cycle partitions of \(d\), dropping the \(O_{d,k}(q^{-1})\) probability that some shifted monic polynomial is not squarefree. Therefore their theorem and (4.2) imply locally uniformly in \(\mathbf z\)
\[
 q^{-d}\sum_{F\ {\rm monic},\,\deg F=d}\prod_i z_i^{\omega_q(F+h_i)-1}
 \longrightarrow \prod_i\frac{(z_i+1)\cdots(z_i+d-1)}{d!}.
\]
On a fixed compact tube of width less than 1 the right side has positive minimum modulus, so actual joint zero-freeness holds for sufficiently large \(q\) uniformly in the shifts. This is an explicit unconditional *correlated-input* global analogue, a direct corollary of the established cycle independence theorem, not an original finite-field prime-tuple theorem. The distinction between large-field fixed-degree and integer macroscopic ranges is crucial.

## 5. Hard obstructions and the crucial distinction from known conjectures

1. **Admissibility is indispensable.** If a prime divides at least one value for every input, once all values exceed that prime, every simultaneous prime tuple is impossible. For our distinct-factor model a few such values may still be prime powers of that prime, but these occur at most \(O_k(\log X)\) times by injectivity; choosing, for example, the family \(L_1=2n, L_2=2n+2\), with \(n\) in a macroscopic interval away from 0, cannot have both adjacent integers powers of 2 except \(1,2\). Thus \(Z(0,0)=0\) exactly for large \(X\). This makes failure of admissibility a real algebraic zero obstruction, not merely a change of a constant.
2. **Short intervals destroy uniformity even in the one-form model.** For any \(m\), choose \(2m\) different primes \(p_j,q_j\), \(1\le j\le m\), and by CRT choose arbitrarily large \(N\) with \(N+j\equiv0\bmod p_j q_j\). On the interval \([N+1,N+m]\), all values have at least two distinct prime factors, so the one-form polynomial has zero constant term. Let \(m\to\infty\). This refutes an unrestricted claim on all growing intervals; the macroscopic restriction cannot be removed.
3. **Tube endpoints are not arbitrary.** In (4.1) for \(a=1\), the limiting entire factor at \(z=-1\) has a zero (both \(1/\Gamma(1+z)\) and the \(p=2\) factor vanish). It is not identically zero, so Rouché on a small circle about \(-1\) gives actual zeros of the finite polynomials approaching \(-1\). Thus even for \(k=1\), a proposed zero-free region containing \(-1\) fails. If repeated forms are allowed, \(k\) identical forms give \(Z_k(t,\ldots,t)=Z_1(t^k)\), so diagonal zeros approach \(e^{i\pi/k}\) and their distance to \([0,1]\) for \(k\ge2\) is \(\sin(\pi/k)\). A dimension-independent width for a stronger class allowing repetitions is impossible. This is not an upper bound on the distinct-form tube of our actual conjecture. Repeated forms can instead be grouped, with a smaller tube depending on multiplicity and limiting pressure using the product of their fugacities.
4. **Correct real pressure and endpoint count do not by themselves force the zero-free mechanism.** As an abstract positive-measure diagnostic, for integer \(m\ge2\) put
\[
 B_m(z)=\left(1+\frac{z-1}{m}\right)^{m^2}
        \frac{1+z^{\lfloor\sqrt m\rfloor}}2 .
\]
This is a normalized positive-coefficient probability generating polynomial. For real \(0\le z\le2\), \(m^{-1}\log B_m(z)\to z-1\) uniformly (the first log has uniform linear Taylor expansion and the second contributes \(O(\sqrt m)\)). Also \(B_m(0)=e^{-m+O(1)}\). Yet some zeros approach \(1\), from \(z^{\lfloor\sqrt m\rfloor}=-1\). Thus even exact real log pressure, correct rare-event exponent, and positivity do not logically imply a thick tube. This is a counterexample to an argument about arbitrary generating functions, not an arithmetic counterexample. The arithmetic candidate demands absence of mesoscopic fugacity phase coexistence, something not encoded in the ordinary Dickson or Goldbach statements. It is precisely why the analytic mechanism would remain a research problem even after all those prime counts were settled.
5. **No automatic generalization to polynomial values of unbounded degree or sublinear intervals, no claim that local factor positivity implies global zero-freeness.** The arithmetic sample space is not a graph model with known correlation-decay estimates. Numerical zeros must not be read as a proof of the conjecture or of the algebraic divisor statement in many variables.

**Finite certificates (not asymptotic evidence of truth).** Direct integer coefficient counts in the accompanying script include twin pairs, two larger constellations, and central Goldbach pairs through \(N=200000\). For a positive-coefficient polynomial and \(x\) on the real cube, multivariate binomial expansion gives \(|Z(z)-Z(x)|\le Z(x+r\mathbf1)-Z(x)\) if each \(|z_i-x_i|\le r\). Hence one exact rational inequality \(Z(x+r\mathbf1)<2Z(x)\) certifies nonvanishing on that polydisk. A rational grid of spacing \(r\) covers the physical cube's tube of width \(r/2\) coordinatewise. Our script certifies all 18 selected diagonal examples for width \(1/200\), and all 10 selected two-coordinate examples for width \(1/400\) using \(201^2\) disk comparisons per example. These are verifiable small-scale certificates, not a fixed-width theorem for all arithmetic systems; simple triangle estimates may require a shrinking width as counts grow. No numerical root finding is used.

## 6. Why this is a genuine new research target, and what it does not claim

The central open problem is the complex tube, not the elementary positive-pressure lemma or its conditional consequences. The canonical observable includes the entire joint probability polynomial, hence all its zero geometry, whereas prime-pattern conjectures alone prescribe one corner or its leading asymptotic. The positive synthetic mixture above shows exactly how real pressure and rare-event exponents can coexist with zeros approaching the physical cube. The conjecture has no embedded prime-count lower bound except nonvanishing at the origin, which alone gives at most a single tuple of prime powers; the normal-family propagation plus the positive input supplies the full logarithmic density.

Primary literature boundary, searched December 2026:

* Classical Selberg–Delange and the modern [Probabilistic interpretation of the Selberg–Delange Method (2025)](https://arxiv.org/abs/2501.17535) give one-variable factor counts for multiplicative distributions and their complex mod-Poisson laws. Our global \(k\ge2\) inputs share one integer variable and are not multiplicative in that variable. [Henriot's Nair–Tenenbaum bounds uniform in the discriminant](https://arxiv.org/abs/1102.1643) and [Matthiesen's linear correlations](https://doi.org/10.1112/plms.12309) are important precedents for real positive weight estimates and finite-complexity linear systems. Section 2 gives a self-contained narrower real cube proof; these prior estimates are not a complex zero-free theorem for parallel one-variable affine forms.
* [Bharadwaj–Rodgers, Large prime factors of well-distributed sequences (2026)](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/large-prime-factors-of-welldistributed-sequences/270043D7BAB4CDA2A601A061FB482AA0) and [2026 Poisson–Dirichlet law for prime predecessors](https://github.com/openai/math/tree/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026) concern the normalized logarithms of large prime factors, not this uniform small-activity count-polynomial zero locus. [2026 generalized von Mangoldt functions and Bateman–Horn on average](https://arxiv.org/abs/2606.15698) averages polynomial coefficients and studies almost-prime patterns; UFZT is worst-case over every permitted affine system. No assertion that almost-all polynomial results imply the conjecture.
* [On the Hardy–Littlewood–Chowla conjecture (October 2026)](https://arxiv.org/abs/2610.20242) advertises cancellation for Möbius on shifted primes. The asserted parity cancellation is not a uniform joint partition-polynomial nonvanishing theorem and is not used. The [2026 study of Goldbach exceptional sets](https://link.springer.com/article/10.1007/s10476-026-00191-z) addresses the exceptional set, not the all-even central representation conclusion here. An [arXiv November 2026 elementary-proof claim](https://arxiv.org/abs/2611.09007) exists; we do not infer community acceptance or use that manuscript. UFZT addresses uniform representations and general affine patterns independently of these claimed results.
* On the analytic/statistical-mechanics side, [Barvinok 2020](https://arxiv.org/abs/2005.11232), [2026 Coupling Independence Implies Zero-Freeness](https://arxiv.org/abs/2610.12456), and [2026 zero-free regions for hypergraph coloring](https://arxiv.org/abs/2601.13796) develop the general *idea* of complex zero-free neighborhoods of physical parameters in partition functions. That method and language are not original here. Their bounded-interaction/coupling models are not the integer affine-factorization ensemble. We make no claim to an efficient prime counting algorithm merely from a zero-free tube; extracting global coefficients can itself be costly.
* Focused searches of these primary corridors did not find the exact uniform multi-activity arithmetic statement. This is a provisional originality judgment, not a comprehensive priority certification. The user-defined SSS* label is an impact target, not peer-reviewed acceptance; the conjecture is newly formulated here, not an official Clay selection.

## 7. Post-proof century engine and strongest falsification path

**If proved tomorrow**, neither the zero geometry nor even the precise prime-pattern statistics would be exhausted. Three specific research programs cross the required fields:

* **Analytic number theory and arithmetic geometry:** compute the residual holomorphic pressure \(\log Z-\lambda\sum_i(z_i-1)\), including its singular-series constants and all higher cumulants; classify dependence on congruence collisions and delineate the optimal complex tube. Extend from primitive linear forms to irreducible polynomial families, norm forms and prime ideals only after deriving appropriate arithmetic moment and local obstruction laws. This would be a genuine local-to-global analytic program, not a blanket Bateman–Horn implication.
* **Complex geometry and statistical mechanics:** study the positive closed zero currents in activity parameter spaces, their limiting edge singularities, multiplicities and phase transitions, and the transfer between independent CRT ensembles, finite-field cycle models and the correlated integer ensemble. Explicitly classify local versus global sources of zero accumulation. Equation (3.1) specifies the harmonic pressure throughout the putative zero-free phase; boundary distribution and residual renormalized currents are uncomputed.
* **Probability, combinatorics and computational mathematics:** the face restriction law (3.4) and its conditional independent Gaussian limit require a complete mixed large-deviation and mod-Poisson classification beyond rare primality. Develop certified continuation and bounds from positive activity to forbidden/complex activity, and understand which finite coefficient computations can certify absence of zeros. An efficient reconstruction of the needed coefficients in bit complexity would be an additional theorem, not a consequence automatically inherited from graph counting.

**Most dangerous falsifier:** a sequence of admissible, distinct, bounded-slope affine systems with moving intercepts and macroscopic intervals, and a sequence of zeros of \(Z\) whose sup distance to the physical cube tends to zero. In particular a mesoscopic coexistence of factorization-count modes, even if all real log moments and the prime-count exponents are correct, can create such zeros. The abstract mixture in §5 shows how; a genuine arithmetic realization of that mechanism would refute UFZT. Prime-power contamination, CRT-inconsistent systems, submacroscopic intervals and numerical root-roundoff are separately controlled and are not valid falsifiers under the hypotheses. A narrower fixed-intercept version would not suffice for the Goldbach step. If the full multivariable tube fails but a uniform diagonal tube survives, the logarithmic order of the all-prime corner still follows from the one-variable proof; mixed slices would no longer follow.

**Assessment:** one original, genuinely open candidate of provisional SSS*-track impact, with explicit self-contained century-level implications and multiple exact calibrations. Stronger upward reach than pure internal spectral laws, but no proof of UFZT, no established priority, no official SSS/SSS+ classification, and no resolution of a named Clay prize problem. Whether it becomes a historical mother conjecture depends on surviving expert red-team tests in the global arithmetic regime.
