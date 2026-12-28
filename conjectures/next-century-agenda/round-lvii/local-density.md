# Local geometry, collisions and exact discrepancy interfaces

No statement in this note proves prime-value infinitude. The singular series is a candidate prime-sampling density, not a density of prime values already established.

## 1. Affine versus norm local densities

For affine \(L_i(x)=a_i\cdot x+b_i\) in \(D\) variables, inclusion-exclusion gives the exact survival factor
\[
\beta_p=(1-1/p)^{-k}\sum_{I\subset[k]}(-1)^{|I|}
{\bf1}_{\operatorname{rank}A_I=\operatorname{rank}[A_I|b_I]}\,
p^{-\operatorname{rank}A_I}.
\]
Indeed, the simultaneous zero set is empty if ranks differ and is an affine space of dimension \(D-\operatorname{rank}A_I\) otherwise. Off finitely many primes ranks equal their rational ranks: choose a nonzero maximal minor of each coefficient and augmented matrix and include primitive coefficient witnesses in their product \(B\ne0\). For bounded height \(H\), \(\log |B|\ll_{D,k}1+\log H\). Distinct rational hyperplanes with individual nonzero equations have \(\beta_p=1+O_k(p^{-2})\) off this set, since individual densities are \(1/p\) and pair intersections at most \(1/p^2\). At bad primes \(p>2k\), an admissible affine system has \(\beta_p=1+O_k(1/p)\) by the union bound. Hence for \(Y>2k\),
\[
\left|\log\prod_{p>Y}\beta_p\right|\ll_k Y^{-1}+\frac{\log|B|}{Y\log Y}
\]
(enlarge \(Y\) by an absolute factor if necessary); use \(\sum_{p>Y}p^{-2}\le1/(Y-1)\) and count primes dividing \(B\) beyond \(Y\). Coincident rational hyperplanes alter the first-order term and cannot be counted as independent slots.

A quantitative affine estimate with bounded determinant/height cannot simply be made uniform over *all* heights: for \(L=(n,n+M)\), \(M\) even, the exact product is
\[
2\prod_{p>2}(1-1/(p-1)^2)\prod_{p\mid M,\,p>2}\frac{p-1}{p-2}.
\]
Fix all local data through \(Y\) using \(M=2\prod_{Y<p\le Z}p\); the tail product grows unbounded as \(Z\to\infty\), by divergence of the prime harmonic series. This does not contradict the locked affinely uniform AMCA at its stated geometry and collision conditions.

**Arbitrary-arity local nonreconstruction.** For \(k\ge3\), \(D=k-1\), \(A=\prod_{p\le k}p\), compare systems \(L_i=x_i\) for \(i<k\) with last form \(L_k=x_1+A(x_2+\cdots+x_{k-1})\) or \(L'_k=L_k+A\). For \(p\mid A\) their mod-\(p\) families coincide and survive with fraction \((1-1/p)^{k-1}\). For \(p\nmid A\) every proper subset of the rows is independent since each last-row coefficient is nonzero. Thus all proper joint local zero counts and survival densities match at every prime. At full arity the rank is \(k-1\); the concurrent system has one common zero, the shifted system none. Inclusion-exclusion gives exact survival difference \((-1)^k p^{-k+1}\) for \(p\nmid A\). Both survive by \(p>k\) and the union bound; the Euler products converge and the full singular series strictly differ since every nontrivial factor ratio has one strict sign relative to 1. Even all proper-subtuple local information is insufficient. For \(k=3\) a smaller example is \((x,y,x+2y)\) vs \((x,y,x+2y+2)\), with odd-prime survival numerators \(p^2-3p+2\) vs \(p^2-3p+3\); the two mod-2 systems coincide. This is a model-level obstruction to marginal reconstruction, not a ZFC nonimplication.

## 2. Exact shifted quadratic root collision law

For \(P_h(n)=(n+h)^2+d\), \(d>0\), a single odd prime root count is \(m_p=1+\chi_p(-d)\), including the ramified case \(\chi_p=0\). At \(p=2\) there is one root. With \(\Delta=h_2-h_1\), the common root count for odd \(p\) is \(m_p\) if \(p\mid\Delta\); otherwise 1 if \(p\mid\Delta^2+4d\), and 0 otherwise. Subtract the two equations, giving \(n+h_1=-\Delta/2\); substituting gives the latter condition. The exact resultant is
\[
\operatorname{Res}(P_{h_1},P_{h_2})=\Delta^2(\Delta^2+4d)
\]
by multiplying \(P_{h_2}\) on the two roots of \(P_{h_1}\), with multiplicities. With common root count \(c\) the pair factor is \((1-(2m_p-c)/p)/(1-1/p)^2\). The correlation ratio relative to individual factors is \((1-(2m_p-c)/p)/(1-m_p/p)^2\), absolutely convergent off the finitely many collisions for distinct shifts. By contrast the single-factor product is only conditionally convergent: off ramification it equals \(1-\chi_p(-d)/(p-1)\), whose product converges to a positive value by the classical quadratic Dirichlet \(L(1,\chi)\) Euler-product convergence, with an absolutely convergent correction. For a fixed irreducible distinct tuple all individual factors and the relative product thus have a positive finite product precisely when every local survival factor is positive.

For arbitrary arity take the **set** \(H=\{h_j\bmod p\}\). In the split case choose \(v^2=-d\) in \(\mathbb F_p^\times\). The union of roots is \((-H+v)\cup(-H-v)\), so
\[
\nu_p=2|H|-|H\cap(H+2v)|.
\]
In the inert case it is 0, in the ramified case and for \(p=2\) it is \(|H|\). For odd split \(p\), full cover requires \(|H|\ge(p+1)/2\) and this sharp bound is attainable: consider the cycle in \(\mathbb F_p\) with step \(2v\); full cover means the complement of \(H\) contains no edge of that cycle, and the largest independent set of the odd cycle has size \((p-1)/2\). This is a complete finite local admissibility test for the fixed same-field shift family: only finitely many primes \(p\le 2k\) can cover the field. Pairwise collisions alone do not count multiple overlaps unless coincident roots are merged.

## 3. Degenerate objects and exact nonabelian norm sampling

* Conjugate linear elements \(n+h\pm\sqrt{-d}\) have identical norms; two independently indexed marks can legitimately be retained, but the rational prime weight is counted once. The ratio to two independent prime weights is not a convergent relative Euler product: at every split prime the common root count is 2, yielding factor \((1-2/p)^{-1}\), and the split harmonic prime sum diverges. Angular phases are opposite, not independent, at every weight.
* If \(d=-a^2\ne0\), \(P=n^2-a^2\) factors, is eventually composite, and has two roots for almost every prime. The nominal single Euler product is zero. If \(d=0\), \(P=n^2\) has one root at every prime and nominal Euler product 1, yet no prime values. Hence local root sets alone cannot certify irreducibility.
* A general quadratic norm carrier must be primitive: if all coefficients are divisible by a prime then every value is divisible by it. The appropriate root criterion uses the actual polynomial, not its monic rescaling.
* A simple cubic analogue of Round XXVII: \(P(m)=27m^3-2=\operatorname{Norm}(3m-\sqrt[3]2)\), irreducible, primitive and locally admissible (mod 2 use odd \(m\), mod 3 constant 1, \(p>3\) degree \(3<p\)). If \(p=P(m)>3\) is prime then \(p\equiv1\bmod3\), and the three distinct roots \(3m,3m\zeta,3m\zeta^2\), with primitive \(\zeta^3=1\), lie in \(\mathbb F_p\). Thus every such prime splits completely in the splitting field of \(x^3-2\), group \(S_3\) by irreducibility and nonsquare discriminant. Its standard rank-two trace is identically 2. In the affine prime cylinder \(p\equiv1\bmod3\) Chebotarev instead gives both identity and 3-cycle (standard trace −1). This is actual pointwise norm-locus versus affine distinction, not a claim of any quantitative thin-prime asymptotic. The analogous quadratic ring-class mechanism is in [ray-class](ray-class.md).

## 4. CRT cylinder and prime-power correction

For a fixed primitive distinct irreducible tuple \(P_j\), a rational period \(q\), residue \(a\bmod q\), assume \(\gcd(q,\prod_jP_j(a))=1\). Substitute \(n=a+qy\). For \(p\nmid q\) substitution is a bijection and preserves \(\nu_p\); for \(p\mid q\) every polynomial value is nonzero mod \(p\), so its factor becomes \((1-1/p)^{-k}\). The expected weighted density **relative to that progression** is
\[
C_{\mathbf P,q}=\mathfrak S(\mathbf P)\prod_{p\mid q}(1-\nu_p/p)^{-1}.
\]
There are exactly \(q\prod_{p\mid q}(1-\nu_p/p)\) allowed residues by CRT at prime powers. The ambient predicted density in each is \(C_{\mathbf P,q}/q\). The sum gives the original density. No additional exponent-dependent local factor appears at \(p^e\). In excluded classes prime values would have to equal a prime divisor of \(q\); finitely many such \(n\) for fixed \(q\), none eventually when \(q\le N^\delta,\delta<2\) and fixed positive quadratic leading coefficients. If a conductor ideal \(\mathfrak m\) is not conjugation invariant, merely demanding \((\alpha)\) coprime to \(\mathfrak m\) may differ from this stronger rational condition. The stronger condition is appropriate when both conjugate marks are used.

For a fixed monic positive quadratic \((n+h)^2+d,\ d\ne0\), squares \(y^2\) can occur only among finitely many solutions \((y-(n+h))(y+(n+h))=d\); non-square proper prime powers have exponent at least 3, and value \(O(N^2)\). There are \(O(N^{2/3}\log N)\) candidate values even without primality of the base. Each has at most two preimages. Thus for fixed tuple of these quadratics and marks bounded by a fixed constant, replacing von Mangoldt weights by prime-only weights costs \(O(N^{2/3}(\log N)^{k+1})\) in the unnormalized sum, uniformly over angular weights and fixed-rank unitary characters. This explicitly differs from the affine \(O(\sqrt N(\log N)^{k+1})\) deletion bound. It is not an estimate for arbitrary nonmonic quadratics or arbitrary growing rank; the proposed AMCA-NL uses prime-only weights and does not require that general deletion. For the fixed-shift dyadic sample this loss is \(o(N)\), and a moving-cylinder relative error from this estimate alone needs \(q\ll N^{1/3-\epsilon}\). No gain from prime-power deletion is silently attributed to a conjecture.

