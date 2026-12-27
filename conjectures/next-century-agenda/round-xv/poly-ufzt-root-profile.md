# Polynomial UFZT: root-profile pressure and the Schinzel boundary

**Round XV, 27 December 2026. Original proposed extension of the open UFZT framework, with conditional theorems and unconditional obstructions.** This is not a proof of the original UFZT, Bunyakovsky, Schinzel H, Bateman–Horn, or the Landau prime-values problem. The two new hypotheses below must not be silently interchanged.

## 1. The two precise hypotheses

For an integer \(X\ge3\), put \(I_X=[X,2X)\cap\mathbb Z\), \(\ell=\log\log X\), and let \(\omega\) count distinct prime divisors. For a family \(\mathbf P=(P_1,\ldots,P_k)\) of primitive, nonconstant, pairwise nonassociate irreducible integer polynomials, require simultaneous admissibility: for each prime \(p\) at least one residue \(n\bmod p\) avoids every root. Require \(P_i(n)\ge2\) on \(I_X\). Define
\[
 Z_{X,\mathbf P}(\mathbf z)=\frac1X\sum_{n\in I_X}
       \prod_{i=1}^k z_i^{\omega(P_i(n))-1}.
\]
Thus \(Z(\mathbf1)=1\) and its coefficients form a finite probability distribution. Let \(\mathcal U_\delta^k=\{\mathbf z:\max_i\operatorname{dist}(z_i,[0,1])<\delta\}\).

**(F) Fixed-poly UFZT (Poly-UFZT-F).** For each fixed such admissible family with positive leading coefficients, there exist \(\delta>0,X_0\) depending on the family such that \(Z_{X,\mathbf P}\) is nonzero on \(\mathcal U_\delta^k\) for all \(X\ge X_0\).

**(M) Polynomial-height moving UFZT (Poly-UFZT-M).** For each fixed \(k,D\ge1,A>0\), there exist \(\delta>0,X_0\) depending only on these parameters, such that for all \(X\ge X_0\) the same nonvanishing holds for **all** the above families of degrees at most \(D\), coefficient height \(\max_{i,j}|[x^j]P_i|\le X^A\), allowed to vary with \(X\). The positivity and nonassociate conditions remain in force. One can restrict to positive leading coefficients without losing the implications below. This strictly stronger *formulation* includes a natural-degree-height subfamily \(P_i(n)\asymp X^{\deg P_i}\) and moving constants with fixed leading coefficient. Whether (F) and (M) differ in truth is open. No coefficient-uniform statement without a height bound is tenable: [Section 1 of the red-team paper](height-counterexamples-and-finite-field.md) gives explicit monic counterexamples with subexponential height.

The distinction between diagonal nonvanishing of \(z\mapsto Z(z,\ldots,z)\) and the full joint tube is retained. All prime-number consequences in this paper require only the appropriate **diagonal** tube. Mixed derivative and distribution consequences use the joint tube.

## 2. Main implications (all conditional on the stated tube)

Let
\[
 \rho_i(p)=\#\{a\bmod p:P_i(a)=0\},\quad
 R_i(X)=\sum_{p\le X}\frac{\rho_i(p)}p,\quad
 K_i=\mathbb Q[x]/(P_i).
\]
These field objects are defined up to canonical isomorphism of the quotient; no splitting-field ordering or chosen root is used by the resulting scalar.

**Theorem A (fixed-family consequence).** (F), or just its fixed diagonal version, gives
\[
 \#\{n\in I_X:P_1(n),\ldots,P_k(n)\text{ all prime}\}
 =X(\log X)^{-k+o(1)}.
\]
In particular \(n^2+1\) assumes infinitely many primes, with \(X(\log X)^{-1+o(1)}\) prime values on \([X,2X)\). The same exponent holds in \([1,X]\) by dyadic summation (discard the initial \(n\le\sqrt X\), then the exponent errors on the remaining large blocks are uniform for the fixed family). This settles conditionally the existence conclusion of Schinzel H and the logarithmic order of Bateman–Horn, **not its leading constants**.

**Theorem B (moving-field root-profile consequence).** Under (M), even without any uniform prime ideal theorem or GRH for moving discriminants, with constants uniform over the specified family,
\[
 \log\frac{N_{\mathbf P}(X)}{X}
   =-\sum_i R_i(X)+O\left(\ell^{1-\theta}(1+\log\ell)^\theta\right)
   =-\sum_i\log\zeta_{K_i}(1+1/\log X)+
      O\left(\ell^{1-\theta}(1+\log\ell)^\theta\right)
\tag{1}
\]
for some fixed \(0<\theta<1\), where \(N_{\mathbf P}(X)\) counts genuine simultaneous primes. In particular \(N_{\mathbf P}(X)\ge X(\log X)^{-\sum_i\deg P_i-o(1)}\). The \(R_i\) are the actual moving root profiles. Irreducibility alone does not license replacing all of them uniformly by \(\ell+O(1)\).

This is a conditional **Dedekind-boundary formula at a real offset**, of logarithmic precision, not an identity for individual prime values and not a constant-factor equivalence. It has two additional consequences for the unrestricted polynomial-height version (including growing linear coefficients):

- for every \(\varepsilon>0\), every sufficiently large modulus \(q\) and every reduced residue \(a\bmod q\) have a prime \(p\equiv a\bmod q\) with \(p\le q^{1+\varepsilon}\); in fact the indicated blocks have \(X(\log X)^{-1+o(1)}\) primes with \(X\) a fixed positive power of \(q\);
- for each \(\varepsilon>0\) every sufficiently large \(Y\) has a prime in \([Y,Y+Y^\varepsilon]\), after harmless rounding (apply the hypothesis with \(X=\lfloor Y^{\varepsilon/2}\rfloor\) and a translating constant).

These powerful uniform implications do not follow from the fixed-family formulation or from the original affine UFZT with bounded slopes and values comparable to the input scale. No claim that the moving conjecture is true is made.

We prove all reductions below using the elementary divisor method and standard classical results explicitly listed at the relevant steps. In particular the serious prime-power deletion issue is not assumed and does not need an ineffective bound depending on a moving polynomial's Siegel constant.

## 3. Unconditional real-activity pressure with arbitrary polynomial-height profiles

Take \(k,D,A\) fixed and \(B=A+D+2\). On \(I_X\) all values are \(\le X^B\) for all sufficiently large \(X\); a fixed polynomial family is a special case, and for it we can take \(B=D+1\). Put \(u_i=t_i-1\), \(0\le u_i\le\eta\), with \(\eta=1/(64k(B+D+1))\). Define the unshifted product \(F(n)=\prod_i(1+u_i)^{\omega(P_i(n))}\). Expand it over the finite labels \((p,i)\) with \(p\mid P_i(n)\), with weight \(u_i\) for a selected label. Under the normalized independent choices, the inclusion probability of label \((p,i)\) is \(u_i/(1+u_i)\). Denote by \(d\) the product of distinct selected primes. Then
\[
 \mathbb E(\log d)\le\sum_i u_i\log P_i(n)\le k\eta B\log X.
\]
Markov's inequality shows that the weight of the subexpansion \(T(n)\) with \(d\le Y=X^{1/2}\) is at least \(F(n)/2\), and at most \(F(n)\), pointwise.

For a nonempty set \(S\subseteq\{1,\ldots,k\}\), put \(\rho_S(p)=\#\{a\bmod p:p\mid P_i(a)\ \forall i\in S\}\) and
\[
 w_p=\sum_{\varnothing\ne S}\rho_S(p)\prod_{i\in S}u_i,\qquad
 w(d)=\prod_{p\mid d}w_p\quad(d\text{ squarefree}).
\]
Primitive polynomials reduce to nonzero polynomials modulo every prime, so \(\rho_S(p)\le D\). Our choice of \(\eta\) ensures \(0\le w_p\le D((1+\eta)^k-1)<1\). By CRT, a fixed choice of selected prime-root residues has average \(1/d+O(1/X)\) on \(I_X\). All weights are nonnegative; summing over roots and selected subsets gives
\[
 \frac1X\sum_{n\in I_X}T(n)=
 \sum_{d\le Y,\,d\ \mathrm{sf}}\frac{w(d)}d
 +O\left(\frac{Y}{X}\sum_{d\le Y,\,d\ \mathrm{sf}}\frac{w(d)}d\right).
\tag{2}
\]
The upper bound is the Euler product over \(p\le Y\). For the lower bound, restrict to primes \(p\le y=X^{1/16}\) and independently select them with probabilities \(w_p/(p+w_p)\le1/p\). The elementary bound \(\sum_{p\le y}\log p/p\le2\log y\) from the Round XIII factorial argument gives expected log product at most \((\log X)/8\). A fixed positive fraction of the Euler mass has product at most \(Y\). Together with \(T\le F\le2T\), these observations give upper and lower bounds up to absolute multiplicative constants by the two products at \(Y\) and \(y\).

At a prime not dividing any pairwise resultant the root sets of the \(P_i\) are disjoint; hence \(w_p=\sum_i u_i\rho_i(p)\). The nonzero integer product of these resultants has modulus bounded by \(X^{O_{k,D,A}(1)}\), by the Sylvester determinant. Any such integer \(b\) satisfies
\[
 \sum_{p\mid b}\frac1p=O_{k,D,A}(1+\log\log\log X).
\tag{3}
\]
Indeed split at \((\log X)^2\); below it use the elementary prime reciprocal sum, above it use the bound on the number of prime factors from \(\log|b|\). Thus collision primes affect the logarithm by at most \(O(1+\log\ell)\). For fixed tuples they are merely finitely many fixed primes (error \(O_{\mathbf P}(1)\)). Since \(w_p\le1\), the quadratic log expansion error summed over primes is bounded. For any fixed \(c>0\), the difference between \(\sum_{p\le X^c}\rho_i(p)/p\) and \(R_i(X)\) is bounded, by \(\rho_i\le D\) and the ordinary prime Mertens estimate. We conclude, after dividing by \(\prod_i t_i\) to account for the shifted exponents,
\[
 \boxed{\log Z_{X,\mathbf P}(\mathbf t)
   =\sum_i (t_i-1)R_i(X)+O_{k,D,A}(1+\log\ell).}
\tag{4}
\]
For fixed families the error is \(O_{\mathbf P}(1)\). This is an **unconditional** real positive-fugacity theorem. It separates arithmetic root variation from phase rigidity, and requires no uniform Chebotarev assertion.

## 4. From root sums to number fields: what is uniform and what is fixed?

For each \(P_i\) of degree \(d_i\) with leading coefficient \(a\ne0\), a root \(\vartheta\) generates \(K_i\) and \(a\vartheta\) has monic integral polynomial \(Q(U)=a^{d_i-1}P_i(U/a)\). It has degree \(d_i\), coefficient height \(X^{O_{D,A}(1)}\), and nonzero discriminant (characteristic zero and irreducibility). For primes not dividing \(a\operatorname{disc} Q\) the number of linear factors of the reduction of \(Q\), and therefore \(\rho_i(p)\), equals the number of degree-one prime ideals above \(p\) in \(K_i\) by the classical Dedekind factorization theorem. The field discriminant is bounded by the polynomial discriminant. Degree bounds make the sum of higher-degree prime ideals and higher powers in the log Euler product uniformly \(O_D(1)\) for real \(s>1\). Bad primes are bounded as in (3). Therefore
\[
 \log\zeta_{K_i}(1+1/\log X)
 =\sum_p \rho_i(p)p^{-1-1/\log X}+O(1+\log\ell).
\]
The replacement of this Abel-weighted sum by \(R_i(X)\) costs \(O_D(1)\). For \(p\le X\), use \(1-e^{-v}\le v\) and \(\sum_{p\le X}\log p/p\le2\log X\). For the tail partition \(X^j<p\le X^{j+1}\) for \(j\ge1\); the same inequality bounds the reciprocal sum in each by \(2(j+1)/j\), and the extra damping is at most \(e^{-j}\). This proves the moving canonical field identity in (1), with no assumption about \(K_i\)'s varying residue at 1.

For each **fixed** irreducible \(P_i\), all bad primes are fixed, and the classical simple pole of the Dedekind zeta at 1 with positive residue gives \(\log\zeta_{K_i}(1+1/\log X)=\ell+O_{K_i}(1)\). Hence
\[
 R_i(X)=\ell+O_{\mathbf P}(1).
\tag{5}
\]
Equivalently this is the Chebotarev first-moment identity: transitivity of the Galois action makes the mean number of fixed roots one, regardless of its permutation group. Using the pole and smoothing makes a full Chebotarev error theorem unnecessary. The foundational analytic facts used here are classical Dedekind factorization and the simple pole; we do not reprove them.

In a moving family, the field changes, so the fixed-field \(O_{K_i}(1)\) must **not** be taken uniform. For illustration, if one separately assumes GRH for the Dedekind zetas of all these degree-bounded fields with \(\log|\Delta_{K_i}|=O(\log X)\), the usual prime ideal theorem under GRH gives the weighted degree-one prime count \(t+O_D(\sqrt t\log^2(|\Delta_{K_i}|t^D))\) (higher prime powers/degrees add at most \(O_D(\sqrt t\log^2t)\)). The finitely many misidentified primes add at most \(O(\log X)\) to the weighted sum. Abel summation from \(t=(\log X)^{10}\) to \(X\) makes the error \(O(1)\); below that threshold the root reciprocal sum is between 0 and \(D\log\log((\log X)^{10})+O_D(1)\). This gives \(R_i(X)=\ell+O(\log\ell)\) uniformly. It is not an unconditional step of the reduction. No 2025–2026 claim about general zeta zero locations is needed.

## 5. Conditional holomorphic transfer

Let the diagonal tube be nonzero, and write \(g(z)=\log Z(z,\ldots,z)\) with \(g(1)=0\). Choose a bounded stadium compactly inside the zero-free tube, containing 0, 1 and a real interval \(J\subset(1,1+\eta)\). Positivity of coefficients bounds \(\Re g(z)\le\log Z(1+\eta,\ldots,1+\eta)=O(\ell)\) on a slightly larger compact stadium. By the positive-real-part disk chain (Round XIV, Lemma 1), \(|g(z)|\ll\ell\) on the smaller closed stadium. Explicitly, \(H=C\ell-g\) has positive real part, \(H(1)=C\ell\); the map \((H-H(a))/(H+\overline{H(a)})\) and Schwarz's lemma compare its modulus in a half-radius disk by a fixed multiple of \(|H(a)|\). A finite chain gives the bound.

Set \(F(z)=g(z)-(z-1)\sum_i R_i(X)\). It has modulus \(O(\ell)\) on the outer boundary and \(O(1+\log\ell)\) on \(J\) by (4). The two-constants principle on the stadium slit along \(J\) gives at 0
\[
 |F(0)|\ll \ell^{1-\theta}(1+\log\ell)^\theta,
\]
where \(0<\theta<1\) is at most the harmonic measure of the slit there and depends only on the fixed tube and \(\eta\). The same bound holds on a compact origin disk with possibly smaller \(\theta\). Since the real logarithm is continuous from 1 and the polynomial is real nonzero on the segment, \(Z(0)>0\), and
\[
 \log Z(0)=-\sum_i R_i(X)+O(\ell^{1-\theta}(1+\log\ell)^\theta).
\tag{6}
\]
In particular \(XZ(0)\ge X(\log X)^{-\sum d_i-o(1)}\); this is much greater than \(X^{2/3}\log X\). For fixed tuples, one may omit the \((1+\log\ell)^\theta\) factor since (4) has constant error, and use (5). Equation (6) is the prime-*power* corner result; its conversion into actual primes is the next lemma.

A weaker shrinking diagonal form also implies uniform existence. If real neighborhoods \(\operatorname{dist}(z,[0,1])<r_X\) are zero-free with \(r_X\ell\to\infty\), truncate \(r_X\) by \(\eta/2\). The positive harmonic function \(C\ell-\log|Z|\) has log-gradient bounded by \(2/r_X\) along \([0,1]\) by the disk Poisson kernel, so
\[
 Z(0)\ge \exp[-C\ell e^{2/r_X}]=X^{-o(1)}.
\]
The same deletion bound below then gives \(X^{1-o(1)}\) genuine simultaneous prime values, but this weaker statement does not identify their logarithmic exponent. It works even without (5).

## 6. Unconditional uniform proper-prime-power deletion

**Lemma (power-sieve proof).** For fixed \(D,A\), a primitive irreducible integer polynomial \(P\) of degree \(1\le d\le D\), height \(\le X^A\), positive values on \(I_X\), satisfies
\[
 \#\{n\in I_X:P(n)=p^j,\ p\ \mathrm{prime},\ j\ge2\}
 \ll_{D,A} X^{2/3}\log X.
\tag{7}
\]
This bound includes moving constants and growing leading coefficients. There is no uniformity assumption on rational or integral points of a moving power curve. Two standard classical inputs suffice: the prime number theorem in a *fixed* arithmetic progression and the Weil bound for multiplicative character sums of a polynomial that is not a power.

Take \(J=\lceil 2B\rceil+1\), \(B=A+D+2\). If \(j>J\), then \(p\le\sqrt X\) and \(j\ll_B\log X\) since \(P(n)\le X^B\). There are at most \(O_B(\sqrt X\log X)\) such possible positive integers \(p^j\), each with at most \(d\) integer preimages.

For each fixed \(2\le j\le J\) we bound even all positive \(j\)-th powers, not only prime powers. Let \(R=X^{1/3}\) and choose primes \(r\in[R,2R]\), \(r\equiv1\bmod j\), omitting primes dividing the leading coefficient and discriminant of \(P\) (for \(d=1\) take the discriminant as 1). Their product is polynomially bounded, so there are \(O_{D,A}(1)\) bad primes of size at least \(R\). The fixed-modulus prime number theorem gives a set \(\mathcal S\) of size \(m\gg_j R/\log R\). At each \(r\) take a multiplicative character \(\chi_r\) of exact order \(j\), extended by zero at zero. If \(P(n)=b^j\), every character value is 1 except at primes dividing \(P(n)\); there are at most \(B\log X/\log R=O_B(1)\) such primes. Thus
\[
 \left|\sum_{r\in\mathcal S}\chi_r(P(n))\right|\ge m-O_B(1)\ge m/2
\]
for large \(X\). Sum the squared absolute value over \(I_X\). The diagonal contributes at most \(mX\). For \(r\ne s\), the function \(\chi_r(P(n))\overline{\chi_s(P(n))}\) is periodic modulo \(rs\). Its sum over a complete period is the product of the two corresponding complete character sums by CRT. Both reductions of \(P\) are squarefree, so they are not scalar multiples of \(j\)-th powers over the algebraic closure; the classical Weil estimate is \(O_D(\sqrt r)\), \(O_D(\sqrt s)\). (For a nonconstant linear polynomial the complete sum is zero.) Over a full block of length \(X\), split into complete periods plus a remainder of length \(<rs\); the latter's absolute sum is at most \(rs\). The offdiagonal terms are therefore \(O_D(X/R+R^2)\) each. Dividing by \(m^2/4\) gives
\[
 O_{D,A,j}(X/m+X/R+R^2)
    =O_{D,A,j}(X^{2/3}\log X).
\]
Sum over the finitely many \(j\) and add large exponents. This proves (7). The use of fixed-order characters, precise degree/squarefreeness hypotheses, and the uniform exclusion of bad primes are essential; replacing a polynomial value by an arbitrary integer range of size \(X^D\) would not suffice.

For the natural height \(P(n)\ll X^d\) there is also an independent geometric proof: for fixed \(2\le j\le d\) the plane curve \(v^j=P(u)\) has degree \(d\) and is absolutely irreducible by Eisenstein over \(\mathbb C[u]\) at a simple root of \(P\). Inside a square of side \(O(X^{d/j})\) (since \(d/j\ge1\)), the [Bombieri–Pila uniform integral-point bound](https://people.maths.ox.ac.uk/pila/alcurves.pdf) is \(O_{d,\epsilon}((X^{d/j})^{1/d+\epsilon})=O_{d,\epsilon}(X^{1/j+\epsilon d/j})\). For \(j>d\) the base of a prime power ranges up to \(O(X^{d/(d+1)})\); there are \(O_d(\log X)\) exponents and at most \(d\) preimages per value. Choosing the geometric \(\epsilon\) small gives a power saving (degree 1 uses direct counting). This second proof by itself need not have a power saving if the moving coefficients make the y-range much taller; (7) handles that case.

By a union bound over \(i\), \(XZ(0)\) differs from the simultaneous prime count by \(O_{k,D,A}(X^{2/3}\log X)\). Since (6) dominates this additive error, deletion costs \(o(1)\) in its logarithm. This proves Theorems A and B, including the shrinking existence implication.

### Uniform linear consequences

For \(q\) and \(a\) coprime, \(1\le a\le q\), choose \(X=\lceil q^{\varepsilon/2}\rceil\), \(P(n)=qn+a\), and fix \(A>2/\varepsilon+1\). The family is primitive, linear, admissible, positive, and height at most \(X^A\). Its root profile is \(R=\sum_{p\le X,p\nmid q}1/p=\ell+O_A(1+\log\ell)\) by (3) applied to \(q\). Hence (M) gives a prime in the block, \(p\le2qX+q\le q^{1+\varepsilon}\) for large \(q\). Similarly to find a prime between \(Y\) and \(Y+Y^\varepsilon\) (for \(0<\varepsilon<1\), other cases follow), take \(X=\lfloor Y^{\varepsilon/2}\rfloor\), \(P(n)=n+Y-X\), rounding \(Y\) to a positive integer, and \(A>2/\varepsilon+1\). Its root profile has the same scale. These are *implications of a stronger uniform conjecture*, not facts about the original bounded-slope, macroscopic-value hypothesis.

## 7. What the full joint tube would additionally tell us

In a fixed compact product of stadia the same disk-chain and two-constants argument can be iterated coordinate by coordinate, starting with the real positive cube. Equation (4) yields there
\[
 \log Z(\mathbf z)=\sum_i (z_i-1)R_i(X)
      +O(\ell^{1-\theta_k}(1+\log\ell)^{\theta_k}),
 \qquad \theta_k>0,
\]
on any prescribed compact inside a smaller tube (take the product of the individual slit harmonic-measure minima). For fixed tuples \(R_i=\ell+O(1)\). Set any designated prime coordinates to zero and the remaining variables to fugacities near 1; ratios give their conditional generating functions. Differentiating on a smaller polydisc using Cauchy estimates, actual means are \(\ell+o(\ell)\), the covariance divided by \(\ell\) tends to the identity, and third derivatives are \(O(\ell)\). Taylor expansion of the centered characteristic function at scale \(\ell^{-1/2}\) proves an independent standard Gaussian limit for the remaining centered factor counts under the prime-power conditioning. Deleting proper powers in the designated coordinates changes the conditional distribution in total variation by \(O(X^{-1/3}(\log X)^{O_k(1)})\) by (7) and the conditional denominator; since \(\omega(P_i(n))\ll_B\log X\), actual means and covariance corrections are negligible too. No Gaussian limit is inferred for a moving coordinate whose root \(R_i\) is not known to grow on the \(\ell\) scale.

## 8. Scope and post-proof agenda

The fixed-to-polynomial-height distinction is substantive. Stronger hypotheses beyond polynomial height are false. Even for fixed polynomials there is no reverse implication from ordinary Bateman–Horn counts to zero-freeness (Round XIV parity models had the correct real exponents and hidden zeros). The difficult analytic continuation is precisely the hypothesis, not a proven lemma.

The research programs are: characterize the uniform field-root profile and its height limits; identify the renormalized analytic pressure beyond logarithmic scale, including local singular-series constants; and seek actual arithmetic zero-divisor geometry/rare-event coefficient counterexamples across fixed and varying Galois types. [Finite-field and height stress tests](height-counterexamples-and-finite-field.md) sharply delimit what these models support. [Audit](audit.md) records the latest literature and the discarded quantum/topology direction. Poly-UFZT strengthens the existing flagship trajectory; it is neither a fifth independent flagship nor a certified SSS+ achievement.
