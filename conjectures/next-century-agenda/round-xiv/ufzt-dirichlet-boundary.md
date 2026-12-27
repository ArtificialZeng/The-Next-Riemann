# From the arithmetic activity tube to the Dirichlet boundary

**Round XIV, 27 December 2026. Original conditional derivations, not a proof of UFZT.** The conjecture is unchanged from [Round XIII](../round-xiii/uniform-factorization-zero-free-tube.md). The new mechanism is a periodic-shift test at **negative** activity, followed by an Euler-product comparison. It works for both parities, needs only unit slopes, and uses neither a prime-in-progressions asymptotic nor a new 2026 theorem. A second, independent Goldbach averaging argument quantifies the odd-character obstruction even for shrinking tubes.

A literature firewall is essential: the 1 October 2026 [uniform exclusion manuscript](https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026), Banks's [explicit account, arXiv:2610.15483](https://arxiv.org/abs/2610.15483), and Guo's [explicit elementary proof report, arXiv:2610.30476](https://arxiv.org/abs/2610.30476) already report the **stronger** uniform endpoint $(1-\beta)\log q\ge c>0$. We neither rely on nor independently certify these manuscripts. This round is an alternative structural implication of an open conjecture, not a new resolution of the historical Siegel-zero problem or RH.

## 1. Precise statement and common analytic input

Retain $\omega(n)$ = number of **distinct** prime divisors, $\omega(1)=0$, and
$$
 P_X(z)=Z_{X,\mathcal L}(z,z)=\frac1{|I|}\sum_{n\in I} z^{\omega(L_1(n))+\omega(L_2(n))-2}.
$$
Write $\ell_X=\log\log X$ for $X>e^e$. All intervals below have length comparable with $X$, values in $[cX,CX]$, and the two primitive affine forms are distinct and admissible. Constants depend on the fixed UFZT witnesses and $c,C,A$, not on the intercepts. In fact fixed **diagonal** tube nonvanishing is enough for all the conclusions of Sections 2–4. Full joint UFZT is used only for the multivariate refinement in Section 5.

**Main conditional theorem.** Under a fixed positive diagonal tube for the $k=2,A=1$ family:

1. For every primitive nonprincipal Dirichlet character $\chi\bmod q$ and every $v\in\mathbb R$,
$$
 \big|L(1+iv,\chi)\big|\gg\frac1{\log(q(2+|v|))}.
$$
2. For every primitive real nonprincipal character, a real zero $0<\beta<1$ satisfies, for every fixed $\varepsilon>0$,
$$
 1-\beta\gg_\varepsilon(\log q)^{-1-\varepsilon}.
$$
More quantitatively, if $d=1-\beta$ and $\eta=(d\log q)^{-1}\ge1$, then for some fixed $0<\theta<1$
$$
 \log\eta\ll (\log\log q)^{1-\theta/2}(1+\log\log\log q)^{\theta/2}.
$$
3. For a negative fundamental discriminant $-q$, the class number satisfies $h(-q)\gg\sqrt q/\log q$. For positive fundamental discriminants the analogue concerns the product of class number and regulator. Constants are conditionally effective given effective witnesses for the tube and its threshold; no numerical unconditional constant is asserted.

A separate theorem below: if only shrinking diagonal tubes of width $r_X$ with $r_X\ell_X\to\infty$ are assumed (uniformly for the Goldbach systems), then for odd primitive real characters and every $\varepsilon>0$, for all sufficiently large $q$,
$$
 (1-\beta)\log q\ge \exp[-(\log q)^\varepsilon].
$$
The same conclusion holds along even-character families with a *fixed bounded* nonresidue multiplier, assuming the corresponding additional bounded-slope tubes. No assertion that such a multiplier exists uniformly is needed for the fixed-tube all-parity theorem.

### Lemma 1 (quantitative pressure on a fixed sub-tube)

Round XIII proved by a positive-divisor Markov truncation, CRT, and the elementary prime harmonic sum that, on a fixed real interval $J\subset(1,1+1/32)$,
$$
 \log P_X(u)=2(u-1)\ell_X+O(1+\log\ell_X).
$$
We recall how to upgrade its holomorphic convergence to a quantitative rate. Let $D$ be a smaller bounded stadium inside the hypothesized zero-free stadium, containing $J$, $[0,1]$, and a fixed small complex neighborhood of $[-t_0,0]$, where $0<t_0<1/4$. Choose its closure strictly inside the original open stadium and inside $|z|<1+1/32$ (choose $J,t_0$ small enough). The normalized logarithm $g_X=\log P_X$, $g_X(1)=0$, exists. Positivity of coefficients gives $\Re g_X(z)\le \log P_X(1+1/32)=O(\ell_X)$ in a slightly larger stadium. The half-plane Schwarz lemma, along a fixed finite chain of overlapping disks from $1$, bounds $|g_X|\ll\ell_X$ uniformly on $\overline D$. Explicitly, for $H=C\ell_X-g_X$ with positive real part, at an anchored center $a$ the map $(H-H(a))/(H+\overline{H(a)})$ has modulus at most one; Schwarz controls it in a half-radius disk and hence controls $|H|$ there by a constant multiple of $|H(a)|$. Compactness requires only finitely many such disks.

Set $E(s)=s^{1-\theta}(1+\log s)^\theta$ for $s\ge2$. In $D\setminus J$, the harmonic measure of the slit $J$ has a positive minimum $\theta$ on the fixed compact neighborhood of $[-t_0,0]$. The two-constants principle for the subharmonic function $\log|g_X(z)-2(z-1)\ell_X|$, using the two bounds above on the slit and outer boundary, gives
$$
 |g_X(z)-2(z-1)\ell_X|\ll E(\ell_X). \tag{1}
$$
One can take any smaller positive $\theta<1$. This is ordinary Dirichlet harmonic measure on a bounded slit domain; the maximum principle gives positivity at each interior point, and compactness a uniform minimum. In particular the estimate holds simultaneously for $z=0$ and $z=-t$, $0\le t\le t_0$. The real logarithm agrees with the holomorphic one along the real zero-free segment because $P_X(1)=1$ and its values there are real nonzero.

The proof uses only the Round XIII elementary real estimate and standard Schwarz and maximum principles. It does not assume the Hardy–Littlewood constants.

## 2. Signed activity and all periodic weights (no character parity restriction)

Fix $0<t\le t_0$, and define the ordinary multiplicative function $f_t(n)=(-t)^{\omega(n)}$; it is **not** completely multiplicative. For every even $h>0$, $h\le X$, on any block of length $X+O(1)$ inside $[X,3X]$ on which the translated values remain comparable with $X$, admissibility of $n,n+h$ and (1) give
$$
 \left|\sum_{n\in I} f_t(n)f_t(n+h)\right|
 \ll X t^2 (\log X)^{-2-2t}\exp(C E(\ell_X)).
 \tag{2}
$$
Indeed the sum is $t^2|I|P_X(-t)$. The factor is $t^2$, not a prime-power approximation. Squares have been included exactly via $\omega$.

**Periodic shift lemma.** Let $u(n)$ be any $q$-periodic complex function of absolute value at most one. Put $Q=q(2+|v|)$. For $s=\sigma+iv$, $1\le\sigma\le2$, on the block $I=(X,2X]\cap\mathbb Z$, for all $X\ge Q^2$ past a fixed sufficiently large threshold,
$$
 \left|\sum_{n\in I} f_t(n)u(n)n^{-s}\right|
 \ll X^{1-\sigma}(\log X)^{-1-t}\exp(C' E(\ell_X)).
 \tag{3}
$$
Constants are uniform for $0<t\le t_0$. To prove it, set $M=\lfloor X/(Q\log^4 X)\rfloor$ and $h_j=2qj$ for $1\le j\le M$. These shifts are even and $\le X$. Replace $f_t(n)$ by $M^{-1}\sum_j f_t(n+h_j)$ in the sum. In changing variables, the lost endpoint terms are $O(h_j X^{-\sigma})$; periodicity makes $u(n+h_j)=u(n)$, and the derivative of $x^{-s}$ bounds the weight error by $O((1+|v|)h_j X^{-\sigma})$. Thus the average error is $O(X^{1-\sigma}\log^{-4}X)$.

By Cauchy–Schwarz, the remaining sum has modulus at most
$$
 O(X^{1/2-\sigma})\left(\sum_{n\in I}\left|M^{-1}\sum_j f_t(n+h_j)\right|^2\right)^{1/2}.
$$
The diagonal contribution inside the square root is at most $|I|/M$, since $|f_t|\le1$. Every offdiagonal pair, after translation of $I$, is exactly a two-form correlation (2), with a nonzero even shift and bounded height-to-length ratio. The intersection of their domains is not a short interval; the whole translated block has length comparable with $X$. Consequently the square root is at most
$$
 O\left(X^{1/2} \left[M^{-1}+t^2(\log X)^{-2-2t}\exp(C E(\ell_X))\right]^{1/2}\right).
$$
Since $M\gg X^{1/2}/\log^4X$ and $t_0<1/4$, its diagonal term and the endpoint error are negligible compared with the right side of (3). This proves (3). In particular for every fixed $t>0$ and every fixed $0<\nu<t$, the exponential error can be absorbed into $(\log X)^\nu$ for large $X$. The reduction has not used $\chi(-1)$, a small nonresidue, a distribution theorem for primes, or any character-specific constants.

## 3. Euler-product recovery of the L-value and real-zero gap

Let $u=\chi$ and, for $\Re s>1$, set
$$
 F_t(s)=\sum_{n\ge1}f_t(n)\chi(n)n^{-s}.
$$
The series converges absolutely there. Its local Euler factor, with $w=\chi(p)p^{-s}$, is precisely
$$
 1-t\sum_{a\ge1} w^a=\frac{1-(1+t)w}{1-w}.
$$
Expansion of logarithms gives
$$
 F_t(s)=L(s,\chi)^{-t}B_t(s),\qquad
 \log B_t(s)=\sum_p\sum_{m\ge2}\frac{(1+t)-(1+t)^m}{m}\chi(p)^m p^{-ms}. \tag{4}
$$
The branches come from absolutely convergent Euler logarithms on $\Re s>1$. For $t\le t_0<1/4$ the $m\ge2$ series and its differentiated series converge absolutely and uniformly on $\Re s\ge1$; indeed $(1+t)/p\le5/8$, and their bounds are $O(t\sum_p p^{-2})$ and $O(t\sum_p(\log p)p^{-2})$, respectively, by the mean-value formula for $(1+t)^m$. Hence $|B_t|\asymp1$ uniformly and $|(\log B_t)'|\ll t$.

The initial absolute sum up to $Q^2$, even at $\sigma=1$, is bounded using nonnegative coefficients:
$$
 \sum_{n\le Q^2}\frac{t^{\omega(n)}}n
 \le\prod_{p\le Q^2}\left(1+\frac{t}{p-1}\right)
 \ll (\log Q)^t. \tag{5}
$$
Here $\sum_{p\le y}1/p=\log\log y+O(1)$, proved in Round XIII; the logarithm of each factor is $t/p+O(p^{-2})$ uniformly. For fixed $t$, sum (3) over dyadic blocks above $Q^2$, taking $\nu=t/2$. The tail is at most $O_t((\log Q)^{-t/2})$ uniformly as $\sigma\downarrow1$ (compare the series $\sum_{j\ge0}(\log Q^2+j\log 2)^{-1-t/2}$ with its integral). One may start at $\max(Q^2,X_0)$ to include the fixed threshold. These block estimates, with the weight already incorporated, justify the Abel limit of $F_t(\sigma+iv)$ at the boundary. They do not rely on ineffective partial-sum bounds on short subintervals.

By (4)–(5), $|L(1+iv,\chi)|^{-t}\ll_t(\log Q)^t$, proving the first statement. For fixed $t$, the implicit constant may depend on $t$ and the tube, which are fixed once and for all. By the classical Dirichlet class-number formula
$$
 h(-q)=\frac{w_{-q}\sqrt q}{2\pi}L(1,\chi_{-q}),\qquad w_{-q}\in\{2,4,6\},
$$
we obtain the class-number conclusion. For real quadratic fields the formula is $h(q)R(q)=\sqrt q\,L(1,\chi_q)/2$, with regulator $R(q)=\log\varepsilon_q$ for the fundamental unit of the full unit group. No assertion about a uniform regulator upper bound is made.

### Real shift comparison (all parities)

The preceding L-value bound already gives $d=1-\beta\gg (\log q)^{-3}$ from an elementary estimate. For $u\in[1-1/\log q,1]$, differentiate the finite sum to $q$ and its Abel tail. The finite part has absolute derivative at most $\sum_{n\le q}(\log n)n^{-u}\ll\log^2q$. Since every full period of a nonprincipal character sums to zero, the partial sum after $q$ is bounded by $q$. The tail derivative is bounded by
$$
 q\int_q^\infty (1+u\log x)x^{-u-1}\,dx\ll\log q.
$$
Thus $|L'(u,\chi)|\ll\log^2q$ and, if $\beta$ is in this interval, $L(1,\chi)\ll d\log^2q$.

There is a sharper inference. We give all steps relative to the classical completed Dirichlet L-function (analytic continuation, functional equation, and order-one Hadamard product). For a real primitive nonprincipal character let $a\in\{0,1\}$ be its parity parameter. The functional equation and the logarithmic derivative of
$\Lambda(s,\chi)=(q/\pi)^{(s+a)/2}\Gamma((s+a)/2)L(s,\chi)$
give, for real $\sigma\ge1$,
$$
 \frac{L'}L(\sigma,\chi)=
 \sum_\rho \Re\frac1{\sigma-\rho}
 -\frac12\log(q/\pi)-\frac12\psi((\sigma+a)/2). \tag{6}
$$
For clarity, in the Hadamard product the real constant in the logarithmic derivative of $\Lambda$ is $\Re B+\sum_\rho\Re(1/\rho)$, with the sum absolutely convergent. Symmetry $\rho\mapsto1-\overline\rho$ makes the real sum of $1/(\sigma-\rho)$ at $1-\sigma$ its negative; the functional equation makes the same true of the completed logarithmic derivatives. Evaluating at $\sigma=2$ and $-1$ cancels the real constant. This proves (6); the classical nonvanishing $L(1,\chi)\ne0$ and the functional equation exclude endpoint zeros of $\Lambda$. All other nontrivial zeros have real part at most one, so their terms in (6) are nonnegative. No Deuring–Heilbronn estimate or zero-density theorem is needed here.

Write $L=\log q$ and $\eta=(dL)^{-1}$. If $dL$ is larger than a fixed small absolute number, the claimed lower bounds on $d$ are immediate. Otherwise integration from $1$ to $1+d$ in (6) gives
$$
 \frac{L(1+d,\chi)}{L(1,\chi)}\ge 2e^{-CdL}\ge 3/2. \tag{7}
$$
Here and below $L(s,\chi)$ with arguments denotes the L-function, while $L$ alone denotes $\log q$. It is positive on the real segment by its Euler product and nonvanishing endpoint. The Euler correction in (4) is positive there and its logarithmic derivative is $O(t)$, so after decreasing the small absolute bound on $dL$,
$$
 F_t(1+d)/F_t(1)\le e^{-c t},
 \qquad |F_t(1+d)-F_t(1)|\gg tF_t(1)\gg t(dL^2)^{-t}. \tag{8}
$$
The first inequality uses (7) with the uniform $O(td)$ Euler error, and the second uses the elementary L-derivative upper bound and the uniform lower bound for $B_t$.

On the other hand, summing the initial Dirichlet polynomial to $q^2$, the difference of weights is at most $d\log n/n$. By (5) this part is $O(dL^{1+t})$; both tails from (3) are $O_{t,\nu}(L^{-t+\nu})$ for any $0<\nu<t$. Thus, for fixed $t$, multiplying (8) by $L^t$ yields
$$
 \eta^t\ll_{t,\nu}\eta^{-1}L^{2t}+L^\nu. \tag{9}
$$
Either $\eta^{1+t}\ll L^{2t}$ or $\eta^t\ll L^\nu$. Given $\varepsilon>0$, choose $t>0$ fixed with $2t/(1+t)<\varepsilon$, $t\le t_0$, and $\nu<t\varepsilon$. This proves $1-\beta\gg_\varepsilon(\log q)^{-1-\varepsilon}$ for both parities.

For the quantitative variant keep the error $E$ in (3). Put $\ell=\log L$ and $t=\sqrt{E(\ell)/\ell}$, which is in $(0,t_0]$ for sufficiently large $q$. Uniformly in this range, the dyadic tail for $s=1,1+d$ is bounded by a constant times
$$
 \int_{\ell+O(1)}^\infty e^{-t x+C'E(x)}\,dx
 \ll t^{-1}L^{-t}\exp(C''E(\ell)).
$$
Indeed $E'(x)\ll E(x)/x$, and $E(x)/x$ eventually decreases, so $C'E'(x)\le t/2$ on the tail. The dyadic sum is bounded by this integral up to a constant because the integrand in the original scale $u=\log X$ varies monotonically for large $u$. The $O(1)$ difference of lower endpoints changes only a bounded factor. Using the Abel limit in (8) as justified above, we obtain
$$
 t\eta^t\ll \eta^{-1}L^{2t}+t^{-1}\exp(C''E(\ell)).
$$
In the first case $(1+t)\log\eta\le 2t\ell+O(1+|\log t|)$; in the second $t\log\eta\le C''E(\ell)+O(1+|\log t|)$. With the stated $t$ both give $\log\eta\ll\sqrt{\ell E(\ell)}$. This proves the quantitative claim in Section 1. Constants in this proof depend on the fixed tube, not on any presumed exceptional character.

**Limit:** neither (9) nor its quantitative form gives bounded $\eta$. The missing endpoint is not a formal corollary of holomorphic pressure convergence; the constants and rate as the negative activity approaches zero matter. The October 2026 literature cited above reports that endpoint by different mathematics. This is not a proof of any complex zero-free half-plane toward GRH.

## 4. An independent odd-parity Goldbach bridge, including shrinking widths

This section audits the proposed prime-scarcity argument without relying on unproved parity heuristics. We use only classical foundational L-function facts, the class-number formula, elementary sieve algebra and the Round XIII pressure argument. The scarcity comparison is also a special large-scale version of Tao–Teräväinen, [Proposition 3.5, JLMS 2022](https://doi.org/10.1112/jlms.12663); their much sharper small-prime information is not assumed.

### 4.1 Classical-input exceptional-prime scarcity at polynomial scales

For real primitive nonprincipal $\chi\bmod q$, define $a(n)=(1*\chi)(n)\ge0$; multiplicativity and the local sums $1+\chi(p)+\dots+\chi(p)^j$ prove nonnegativity. Let $S(x)=\sum_{n\le x}a(n)/n$. With $y=\lfloor\sqrt x\rfloor$, split the convolution into divisors $d\le y$ and $d>y$. For the first part,
$$
 \sum_{d\le y}\frac{\chi(d)}d H_{\lfloor x/d\rfloor}
 =\sum_{d\le y}\frac{\chi(d)}d(\log x-\log d+\gamma)+O(x^{-1/2}).
$$
The second part is $\sum_{m\le x/(y+1)}m^{-1}\sum_{y<d\le x/m}\chi(d)/d$, bounded by $O(q\log x/\sqrt x)$ by periodic partial sums. Extending the first sums to infinity has error of the same order, since partial summation yields tails $O(q/y)$ and $O(q(1+\log y)/y)$. Thus
$$
 S(x)=L(1,\chi)(\log x+\gamma)+L'(1,\chi)+O(q(1+\log x)/\sqrt x). \tag{10}
$$
The sign of $L'$ here is positive because $L'(1)=-\sum \chi(d)\log d/d$. The classical class number formula (for either sign of the fundamental discriminant) gives $L(1,\chi)\gg q^{-1/2}$: the integer class number is positive, and in the real case the regulator is bounded below by an absolute positive constant (a fundamental unit $>1$ with norm $\pm1$ has integral trace, hence is at least the golden ratio). This lower bound is effective. For $x\ge q^6$, the error in (10) divided by $L(1)$ is $o(1)$.

If $dL$ is sufficiently small, (6) implies $L'/L(1)\ge d^{-1}-C\log q$; hence $S(q^6)\gg L(1)\eta\log q$. But $S(q^{14})-S(q^6)\ll L(1)\log q$ by (10). For $m\le q^6<p\le q^8$ the products $mp$ are distinct for distinct $(m,p)$: a second prime $>q^6$ could not divide $m$. Multiplicativity gives their total contribution as $S(q^6)\sum_{q^6<p\le q^8}(1+\chi(p))/p$. They all lie in the difference of the two ranges. Nonnegativity proves
$$
 \sum_{q^6<p\le q^8,\,\chi(p)=+1}\frac1p\ll\eta^{-1}. \tag{11}
$$
This weighted scarcity is sufficient; it does NOT assert that almost every small prime is a nonresidue, or that $(-1)^{\omega(n)}=\chi(n)$ for almost all integers.

### 4.2 Elementary progression sieve in the needed range

For $Y\in[q^7,q^8/4]$, any residue $a\bmod q$ coprime to $q$ contains $O(Y/(\varphi(q)\log Y))$ primes in $[Y,3Y]$. Here is a direct Selberg upper-bound argument so that no distribution result in APs is an extra hypothesis. Put $z=(Y/q)^{1/8}$ (integer part), and let $D$ be the squarefree integers $\le z$ coprime to $q$. For each candidate $n\equiv a\bmod q$, its indicator of being a prime in this interval is at most $(\sum_{d\in D,d\mid n}\lambda_d)^2$ whenever $\lambda_1=1$, since a prime $>z$ contributes only $d=1$. Expanding and counting CRT residue classes gives
$$
 \#\{p\in[Y,3Y],p\equiv a\}\le O(Y/q)\sum_{d,e\in D}\frac{\lambda_d\lambda_e}{[d,e]}+O((\sum_d|\lambda_d|)^2).
$$
The main term is nonnegative. Using $\gcd(d,e)=\sum_{l\mid d,e}\varphi(l)$, the quadratic form equals $\sum_{l\in D}\varphi(l)y_l^2$, where $y_l=\sum_{d\in D:l\mid d}\lambda_d/d$. Choose
$$
 G=\sum_{l\in D}1/\varphi(l),\quad y_l=\mu(l)/(\varphi(l)G),\quad
 \lambda_d=d\sum_{l\in D:d\mid l}\mu(l/d)y_l.
$$
Finite divisor inversion verifies the defining relation and $\lambda_1=1$; the main quadratic form is $1/G$, and $|\lambda_d|\le d/\varphi(d)\le d$ by writing $l=dm$. The error is therefore $O(z^4)$. Grouping the positive terms of $\sum_{n\le z,(n,q)=1}1/n$ by their squarefree radicals shows this sum is at most $G$, because the total reciprocal sum for a fixed radical $l$ is $1/\varphi(l)$. Conversely every integer factors uniquely as a part supported on primes dividing $q$ and a coprime part. Hence
$$
 H_{\lfloor z\rfloor}\le(q/\varphi(q))\sum_{n\le z,(n,q)=1}1/n,
 \qquad G\ge(\varphi(q)/q)\log z.
$$
As $\log z\asymp\log Y$, the main term has the asserted bound, and $z^4\le(Y/q)^{1/2}$ is negligible. This is precisely the elementary Brun–Titchmarsh-type upper estimate needed below.

### 4.3 The Goldbach family and averaging over N and Y

Assume $\chi(-1)=-1$. For each $Y\in[q^7,q^8/4]$ take all even multiples $N$ of $q$ in $[3Y,4Y]$, of which there are $\gg Y/q$. Apply the tube to $L_1(n)=n,L_2(n)=N-n$, $I=[Y,2Y)\cap\mathbb Z$. They are admissible, primitive, unit-slope, and all values lie in $[Y,3Y]$. If $R_N(Y)$ is the number of actual ordered prime pairs in this interval and $P_Y(0)$ the prime-power atom, then
$$
 R_N(Y)\ge |I|P_Y(0)-O(\sqrt Y\log Y). \tag{12}
$$
Indeed for each form the proper prime powers in its $O(Y)$ range are at most $O(\sqrt Y\log Y)$ and each occurs at most once. A prime $>Y\ge q^7$ cannot divide $q$. For every pair counted, $\chi(N-n)=-\chi(n)$, and exactly one prime has character $+1$. Charge the pair to that prime. The number of possible partners for a given charged prime is bounded by the estimate of Section 4.2, in residue $-p\bmod q$, with an extra factor two for the two ordered positions. If a common lower bound is $R_N(Y)\ge YB_Y$, then
$$
 \sum_{Y\le p\le3Y,\chi(p)=+1}\frac1p\gg
 \frac{\varphi(q)}q\, B_Y\log Y. \tag{13}
$$
This follows by counting at least $cY^2B_Y/q$ pairs, dividing by the upper bound for the number charged to each prime, then dividing the resulting prime count by $3Y$. Choose $Y=4^j q^7$ with $4Y\le q^8$; there are $\gg\log q$ pairwise disjoint intervals. Comparing the sum of (13) with (11) is the additional log factor absent from an argument using only one $N$.

For a fixed tube, (1) and (12) give $B_Y\gg(\log Y)^{-2}\exp(-C E(\ell_Y))$. Throughout the chosen range $\ell_Y=\log\log q+O(1)$. Therefore
$$
 \eta\ll \frac q{\varphi(q)}\exp(C E(\log\log q)).
$$
The elementary Mertens bound gives $q/\varphi(q)\ll 1+\log\log q$: split its prime factors at $(\log q)^2$, and bound the sum of reciprocals beyond that cutoff by  $O(1)$ using $\prod_{p\mid q}p\le q$. This independent odd-parity route slightly sharpens the displayed exponent for $\log\eta$, with $E$ instead of $\sqrt{\ell E(\ell)}$, for its own tube constants.

For a shrinking stadium of radius $r_X\le 1/64$, the real positive bound in Section 1 gives $U(z)=C\ell_X-\log|P_X(z)|>0$ harmonic on the stadium, $U(1)=C\ell_X$. At each real $x\in[0,1]$ the disk of radius $r_X$ is contained in the stadium. The Poisson kernel on any smaller concentric disk gives $|U'(x)|/U(x)\le2/r_X$ by differentiating at its center and taking radii up to $r_X$. Integrating along the segment yields
$$
 P_X(0)\ge \exp(-C\ell_X e^{2/r_X}). \tag{14}
$$
No real point zero can be hidden because the real logarithm is continuous from 1. Put $r(q)=\inf_{q^7\le X\le q^8}r_X$ (truncate at $1/64$); if $r_X\ell_X\to\infty$, then $r(q)\log\log q\to\infty$. In particular $\ell_Xe^{2/r_X}=o(\log X)$, so (12) loses a negligible number of proper powers. Substituting $B_Y\ge c\exp(-C(\log\log q)e^{2/r(q)})$ in (13) and summing gives
$$
 \log\eta\le C(\log\log q)e^{2/r(q)}+O(1+\log\log\log q). \tag{15}
$$
In fact the $-2\log\log q$ term from the two log gains can be retained. Under the assumed shrinking condition the right side is $(\log q)^{o(1)}$, proving the claimed subexponential-in-$\log q$ exclusion. This is weaker than a fixed logarithmic-power gap, but stronger in order than the classical ineffective $q^{-\varepsilon}$ scale, relative to the hypothesis. For $r_X\ge c_*/\ell_X$ with fixed $c_*>2$, (14) still dominates the proper-power loss; (15) yields $\log\eta\ll \ell_q(\log q)^{2/c_*}$. This gives an explicit necessary tube-width constraint for hypothetical extremely exceptional sequences, not a proof of imaginary-axis zero locations.

For even characters, the identity for $N-n$ instead has a **plus** sign. For a bounded fixed prime $p_0$ with $\chi(p_0)=-1$, the family $n,p_0n+b$ with $b\equiv0\bmod q$, $b\not\equiv0\bmod p_0$, has exactly one split prime in each prime pair. Take $b\in[Y,2Y]$, even multiples of $q$ if $p_0$ is odd; for $p_0=2$ one has $q$ odd and take odd multiples. Discard the multiples of $p_0$; a positive fraction remain. The family is primitive and admissible at 2 by these parity choices, and at every other prime at most two residues are excluded; its height is comparable with $Y$ with constants depending on fixed $p_0$. The same charging proof uses the partner progression $p'\equiv p_0p\bmod q$ or its inverse, and a fixed larger $O(Y)$ interval (restrict the upper endpoint by a fixed factor depending on $p_0$ and use a larger fixed disjoint scale factor instead of 4). This proves the same shrinking statement along such families. But one cannot turn a least nonresidue that grows with $q$ into a fixed UFZT slope. For instance, quadratic reciprocity and primes $q\equiv1\pmod{8\prod_{p\le B}p}$ give even primitive characters taking $+1$ at all primes $p\le B$; this is not a sequence of exceptional zeros, only a demonstration that bounded nonresidue is not automatic. Section 3 avoids this gap altogether for fixed tubes.

For completeness the shrinking odd zero gap gives a conditional class-number bound as well. The classical effective zero-free region except possibly one real zero is the additional input here. For $\sigma_0=1+1/\log q$, Euler factors imply $L(\sigma_0,\chi)\ge \zeta(2\sigma_0)/\zeta(\sigma_0)\gg1/\log q$. In (6) the sum at $\sigma_0$ is $O(\log q)$ by the Euler bound on $L'/L$ there and the gamma term. For every nonexceptional zero with $|\Im\rho|\le1$, $1-\Re\rho\gg1/\log q$; for $|\Im\rho|>1$ the denominator itself gives a uniform comparison. Consequently its summand for $1\le\sigma\le\sigma_0$ is bounded by a constant times the summand at $\sigma_0$. Integrating (6) then gives
$$
 L(1,\chi)\gg \frac1{\log q}\min\{1,d\log q\},
$$
omitting the exceptional term if none exists. Combining with (15) and the class-number formula gives, for odd characters, $h(-q)\gg_\varepsilon (\sqrt q/\log q)\exp[-(\log q)^\varepsilon]$. No Deuring–Heilbronn or Page–Siegel/ineffective Siegel bound is invoked. The shrinking constants are conditional on the stated width function and threshold. This weaker shrinking result is not derived from the fixed negative-activity argument: that argument requires a **fixed** $t>0$ and control of its whole dyadic tail.

## 5. Rare-event diagnostic at the corner (full joint fixed tube)

A further consequence strengthens the test of arithmetic parity at small fugacity. Under full joint UFZT, the same two-constants argument may be applied successively to the $k$ coordinates, starting from the real cube in Round XIII. Uniform boundedness of the holomorphic logarithm on a compact product of stadia follows from the same disk-chain argument (one coordinate at a time from $\mathbf 1$); on a fixed origin polydisc,
$$
 \log Z(\mathbf z)=\ell_X\sum_i(z_i-1)+O(E_k(\ell_X)),\qquad
 E_k(s)=s^{1-\theta_k}(1+\log s)^{\theta_k},\quad \theta_k>0.
$$
The repeated harmonic-measure loss can be taken as the product of the $k$ minima. In particular $b_i=\partial_i\log Z(0)\sim\ell_X$ uniformly. Write $a_\alpha=[\mathbf z^\alpha]Z$ and
$$
 H(\mathbf z)=\log(Z(\mathbf z)/a_0)-\sum_i b_i z_i.
$$
It begins at degree two. On a smaller fixed polydisc, Cauchy gives $|[\mathbf z^\beta]H|\ll E_k(\ell_X)R^{-|\beta|}$. Dividing the coefficient of $e^{\sum b_i z_i}e^H$ by that of $e^{\sum b_i z_i}$, the difference from one is bounded by $\exp(H_{\rm abs}(\alpha_i/b_i))-1$, because the falling-factorial weights in the convolution are bounded by powers of $\alpha_i/b_i$. If $s=\sum_i\alpha_i/(b_iR)<1$, then $H_{\rm abs}\ll E_k(\ell_X)s^2/(1-s)$ by the multinomial expansion. It follows that
$$
 \frac{a_\alpha}{a_0}=(1+o(1))\prod_i\frac{b_i^{\alpha_i}}{\alpha_i!}
 \quad\text{uniformly if } |\alpha|=o(\ell_X/\sqrt{E_k(\ell_X)}).
$$
For fixed $\alpha$, the $b_i$ can be replaced by $\ell_X$; for growing $\alpha$, retain the exact $b_i$.

For distinct $i,j$, exactly
$$
 \frac{a_{e_i+e_j}a_0}{a_{e_i}a_{e_j}}-1
 =\frac{\partial_i\partial_j\log Z(0)}{b_i b_j}
 =O(E_k(\ell_X)/\ell_X^2).
$$
The single-coordinate counterpart is $2a_{2e_i}a_0/a_{e_i}^2-1$. Proper prime powers may be deleted in every coordinate constrained to be prime at an exponentially negligible relative cost, by (12) and the corner pressure estimate. “Two distinct prime factors” is **not** synonymous with semiprime.

For general fixed $k$, redefine $P_X(z)=Z(z,\ldots,z)$. The scaled diagonal corner satisfies $P_X(w/\ell_X)/P_X(0)\to e^{kw}$ locally uniformly in fixed complex $w$, by Taylor's theorem and the derivative bounds (only fixed diagonal tube needed). Thus for $w>0$
$$
 \frac{P_X(-w/\ell_X)}{P_X(w/\ell_X)}\to e^{-2kw}.
$$
It measures parity of the shifted total distinct-prime count under the $w/\ell_X$-tilted distribution. An actual sequence tending to $\pm1$, or tending to any other limit, would refute fixed UFZT; a negative value with $P_X(0)>0$ even certifies a real negative zero within $w/\ell_X$ by the intermediate-value theorem. This is a rigorous **targeted falsification test**, not a claim that hypothetical Siegel bias automatically yields such a tilted asymptotic. The exact synthetic models and primorial calculations are in [the pressure-test manuscript](parity-collision-zero-geometry.md).
