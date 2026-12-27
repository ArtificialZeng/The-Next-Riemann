# Sharp red-team boundaries for Poly-UFZT: height, collision laws, and finite-field monodromy

Round XV, 27 December 2026. The statements below are unconditional except where identified as consequences of the open tube. They are not a proof of the integer prime-value conjecture. The most important negative result is an explicit **monic moving-constant** counterexample at a height substantially below exponential in the length of the input interval.

## 1. The superpolynomial-height obstruction

### 1.1 A simple deterministic obstruction

For a fixed integer \(d\ge2\), set \(B_X=\prod_{p\le2X}p\) and \(P_X(x)=x^d+B_X\). This is monic, primitive, Eisenstein at 2, and admissible: for primes dividing \(B_X\) the only root is 0, and for primes above \(2X>d\) there are at most \(d<p\) roots. For every integer \(n\in[X,2X)\), choose any prime \(p\mid n\). Since \(v_p(B_X)=1\) and \(v_p(n^d)\ge2\), \(v_p(P_X(n))=1\), and \(P_X(n)>p\). Thus every value has at least two distinct prime factors, so the factor-support polynomial vanishes **exactly at zero**. There is no prime-power loophole. The classical prime number theorem gives \(\log B_X=(2+o(1))X\).

### 1.2 A stronger subexponential construction

**Theorem.** For every fixed \(d\ge2\) and all sufficiently large integers \(X\) there is a positive integer \(C_X\) such that
\[
 P_X(x)=x^d+C_X
\]
is monic, primitive, irreducible and admissible, has **no** prime-power value on \([X,2X)\), and
\[
 \boxed{\log C_X\ll_d \sqrt X+\frac{X}{(\log X)^{\tau(d)-1}}.}\tag{8}
\]
Here \(\tau(d)\) is the number of positive divisors of \(d\). Moreover \(P_X(n)\asymp C_X\) uniformly on the block. In particular for \(d=2\) the height is at most \(\exp(O(X/\log X))\), yet \(Z_{X,P_X}(0)=0\). For any fixed \(B>0\) one can choose a fixed degree with \(\tau(d)-1\ge B\), making even the coefficient scale \(\exp(O_d(X/(\log X)^B))\) too large for an unrestricted-degree-fixed-per-instance tube conjecture. Degree dependence is explicit; this does not refute polynomial-height uniformity.

**Proof.** Take \(y=\lfloor\sqrt X\rfloor\). For every prime \(2d+3\le p\le y\), independently choose a uniform \(a_p\in\mathbb F_p^\times\), and prescribe \(C\equiv-a_p^d\pmod p\). For a given \(n\) not divisible by \(p\), the probability this prime is assigned to divide \(n^d+C\) is
\[
 u_p=\frac{\gcd(d,p-1)}{p-1};
\]
if \(p\mid n\) the probability is zero. This follows from the cyclic multiplicative group: the equation \(a_p^d=n^d\) has precisely \(\gcd(d,p-1)\) nonzero solutions. The variables are independent across these primes for each fixed input \(n\). Since \(u_p\le1/2\), the failure probability is
\[
 \prod_{p\nmid n}(1-u_p)=
 \left(\prod_{2d+3\le p\le y}(1-u_p)\right)
 \prod_{\substack{p\mid n\\ 2d+3\le p\le y}}(1-u_p)^{-1}.
\]
The elementary divisor identity \(\gcd(d,p-1)=\sum_{r\mid d,r\mid p-1}\varphi(r)\) and Mertens in each *fixed* arithmetic progression yield
\[
 \sum_{2d+3\le p\le y}u_p
 =\sum_{r\mid d}\varphi(r)\frac{1}{\varphi(r)}\log\log y+O_d(1)
 =\tau(d)\log\log y+O_d(1).
\]
Here replacing \(1/(p-1)\) by \(1/p\) costs \(O_d(1)\); we use the classical fixed-modulus prime reciprocal theorem, obtainable also from Dirichlet nonvanishing at 1 and Abel smoothing as in the first manuscript. The base product is \(\ll_d(\log y)^{-\tau(d)}\). Write \(b_p=u_p/(1-u_p)\ll_d1/p\). The second product expands as \(\sum_{s\mid n,\ s\ \mathrm{sf}}\prod_{p\mid s} b_p\), over the selected primes. Among the \(X\) inputs a multiple of \(s\le2X\) occurs at most \(2X/s\) times. The sum of the second products divided by \(X\) is therefore at most
\[
 2\prod_p(1+b_p/p)\ll_d1
\]
where the infinite upper product converges. Thus the expected number of uncovered inputs is \(O_d(X/(\log X)^{\tau(d)})\). Fix a choice of the residues achieving at most that many.

For each uncovered input \(n\), choose a distinct fresh prime \(p_n\in(2X,C_1 X\log X]\) and prescribe \(C\equiv-n^d\bmod p_n\). There are enough such primes by the classical prime number theorem with a fixed large \(C_1\); alternatively sufficiently wide Chebyshev bounds suffice. Every input now has at least one designated divisor \(p_n\) (for covered inputs choose any already assigned one). Also prescribe \(C\equiv2\bmod4\) and \(C\equiv0\bmod p\) at the remaining small odd primes \(p<2d+3\). All moduli are coprime, and full CRT modulus \(M\) satisfies
\[
 \log M\ll_d \sqrt X+\frac{X}{(\log X)^{\tau(d)-1}}
\]
using Chebyshev's upper bound for the sum of logs of the small primes and \(O(\log X)\) per fresh prime. Since it includes every small prime up to \(y\) and 4, Chebyshev's lower bound gives \(M\gg X^d\) for sufficiently large \(X\).

One designated divisor is enough after the following **prime-power elimination by varying the CRT representative**. Let \(C_0\in[0,M)\) be the least nonnegative CRT representative and consider \(C=C_0+jM\), \(1\le j\le X^2\). For a fixed \(n\), the value \(n^d+C\) lies between \(M\) and \((X^2+2)M\), and is divisible by its designated prime \(p_n\). If it has only one distinct prime divisor, it equals \(p_n^a\) for some positive integer \(a\). There are at most \(1+\log(X^2+2)/\log2=O(\log X)\) such powers in this multiplicative range, each excluding at most one \(j\). A union bound over the \(X\) inputs excludes \(O(X\log X)<X^2\) representatives. Choose a remaining one, \(C_X\). It yields at least two distinct prime divisors of **every** value. It is positive, \(C_X\ge M\gg X^d\), and \(\log C_X\le\log M+O(\log X)\), proving (8).

Irreducibility follows directly from Eisenstein at 2 (\(v_2(C_X)=1\)). For each prime \(p\le2d+2\), \(C_X\equiv0\bmod p\) and 1 is not a root; every larger prime has \(p>d\) and cannot have a root at every residue. Thus admissibility is exact, not approximate. The constant moves but the leading coefficient is always 1. QED.

### 1.3 Polynomial-size CRT moduli cannot accomplish this covering

There is a complementary elementary barrier, which must not be confused with a proof of polynomial-height UFZT. Suppose a prescribed finite set of primes \(S\) has product \(\le X^A\), and at each prime there are at most \(d\) forbidden residues and at least one allowed residue. CRT and exact inclusion–exclusion give
\[
 \#\{n\in I_X:\ n\text{ avoids every forbidden residue}\}
 =X\prod_{p\in S}(1-\rho(p)/p)
   +O\left(\prod_{p\in S}(1+\rho(p))\right).
\]
The error comes from summing the floor error over all selected residue choices for all subsets of \(S\). If \(r=|S|\), then \(\prod_{p\in S}p\ge r!\) and \(r=O_A(\log X/\log\log X)\), so the error is \(X^{o(1)}\). For \(p\le2d\), admissibility gives fixed-factor lower bounds \(1/p\). For larger primes, the product is bounded below by a constant times \(\exp(-d\sum_{p\in S}1/p)\), using the log expansion and summability of \(1/p^2\). Split the reciprocal sum at \((\log X)^2\). Ordinary prime Mertens and the size bound on the product show \(\sum_{p\in S}1/p\le\log\log\log X+O_A(1)\). Hence the count of uncovered inputs is
\[
 \gg_{d,A} X/(\log\log X)^d
\]
for sufficiently large \(X\). Therefore a CRT covering guaranteed using a *polynomial-sized modulus* cannot eliminate all candidate inputs. This is not a lower bound on the smallest representative of a potentially much larger CRT modulus, and numbers that avoid the prescribed primes may still be composite because of other primes. So it does not exclude every conceivable polynomial-height counterexample. We found no such counterexample.

One must also retain the macroscopic input interval and value/height normalization: even the fixed quadratic \(n^2+1\) on arbitrary far-away short blocks can be forced by CRT to have two distinct factors at every input, by using sufficiently large primes \(1\bmod4\) and solving for the starting point modulo those primes. Those blocks are not \([X,2X)\) at the analytic scale of their input values.

## 2. Polynomial local factors: uniform nonvanishing and collisions are not the same question as global nonvanishing

For every admissible primitive family of \(k\) polynomials with degrees at most \(D\), a CRT factor is exactly
\[
 Q_p(\mathbf z)=p^{-1}\sum_{a\bmod p}\prod_{i:P_i(a)=0\bmod p} z_i.
\]
There are at most \(kD\) excluded residues, and at least one surviving. Hence its constant coefficient is at least \(1/(kD+1)\), uniformly in height, and \(Q_p(\mathbf x)\) is at least that number for \(\mathbf x\in[0,1]^k\). The telescoping estimate for a monomial of degree at most \(k\) gives
\[
 |Q_p(\mathbf z)-Q_p(\mathbf x)|\le k\delta(1+\delta)^{k-1}
\]
within the sup-polydistance \(\delta\) of \(\mathbf x\). Take \(\delta=1/(8k(kD+1))\); this is less than half the real lower bound. All local factors are in the open right half-plane. This does not even require polynomial-height coefficients. The preceding counterexample shows that local nonvanishing alone cannot produce a global tube.

Distinct, irreducible and admissible conditions have separate roles: repeated or associate polynomials repeat the same coordinate and reduce the independent exponent; reducible polynomials can force multiple factors without a fixed prime divisor; nonprimitive or inadmissible systems have local obstructions. The fixed irreducible field may vary through different transitive permutation groups. Burnside mean one remains a true **fixed-field** statement; it is not an effective uniform Chebotarev statement at input length \(X\). See the root-profile formula in the companion paper for what can be said without one.

## 3. Finite-field quadratic models \(F(T)^2+G(T)\)

Let \(q\) run through odd prime powers and \(m\) be fixed. We count distinct monic irreducible factors in \(\mathbb F_q[T]\) (not multiplicities). These are finite characteristic analogues, not an argument transferring to the integers.

### 3.1 Two exact elementary models

Take \(F(T)=T+a,\ a\in\mathbb F_q\) uniformly and \(G(T)=T\). The polynomial \(F^2+T=T^2+(2a+1)T+a^2\) has discriminant \(4a+1\), uniformly distributed. Thus \((q-1)/2\) are irreducible, \((q-1)/2\) split into distinct linear factors, and one is a repeated linear square. The shifted factor-count polynomial is exactly
\[
 \frac{(q+1)+(q-1)z}{2q},
\]
whose only root is \(-(q+1)/(q-1)\). The prime-power correction here is explicit, rather than ignored.

For \(G_1=c_1T,G_2=c_2T\), with distinct nonzero \(c_1,c_2\in\mathbb F_q\), the discriminants \(4c_i a+c_i^2\) are distinct affine forms with different roots. For the quadratic character \(\chi\), their individual sums vanish, and their product character sum is \(-\chi(c_1c_2)\). Indeed for \(r\ne s\), counting \(y^2=(x-r)(x-s)\) gives \(q-1\) pairs \((x,y)\), since \((2x-r-s-2y)(2x-r-s+2y)=(r-s)^2\); therefore the sum of the quadratic character is \(-1\). The two zero-discriminant inputs affect counts only by \(O(1)\). The four joint binary factor-count probabilities are \(1/4+O(1/q)\) uniformly in the two constants. Their bivariate polynomial converges to \((1+z_1)(1+z_2)/4\), nonzero on a fixed small tube about the physical cube.

In contrast if \(G=c\ne0\) is constant with \(-c\) a square, \(F^2+c=(F-\alpha)(F+\alpha)\) and no irreducible values occur for \(\deg F>0\). If \(-c\) is nonsquare, these two blocks are exchanged by Frobenius over the quadratic constant extension. Every irreducible-factor degree in \(F^2+c\) is even (nonconstant blocks disjoint, since \(2\alpha\ne0\)). Hence the naive \(S_{2m}\) law is false already on constant nonsquare shifts, despite irreducibility of the original polynomial in \(F\) over the base field. In this case a full cycle corresponds to a full \(m\)-cycle under Frobenius squared on one block, not a uniformly random \(2m\)-permutation. Separability and geometric irreducibility are independent hypotheses. When characteristic is not large/odd, inseparable examples such as the classical \(U^8+T^3\) over \(\mathbb F_2\) can even evade naive prime-value predictions.

### 3.2 Nontrivial joint cycle law in the geometrically nonsquare case

The following gives a direct monic quadratic calibration for \(\deg G_i<2m\). The underlying mechanism is classical, not a claimed new finite-field Bateman–Horn breakthrough: Entin's [2016 large-field Bateman–Horn theorem, Thms. 1.2 and 2.3](https://arxiv.org/abs/1409.0846) gives joint symmetric-group and wreath-product factorization laws for its separable monic-in-\(U\) family when sampling polynomials of fixed degree (not necessarily monic) under the theorem's slope condition. Entin's [2021 hyperplane-section result](https://arxiv.org/abs/1805.05454) likewise captures product symmetric monodromy under quasireflexivity. The following elementary Hermite-interpolation argument checks the relevant monic parameter space and the joint geometry rather than inferring it from single-family counts.

**Proposition.** Fix \(m\ge4\) and \(k\). Suppose \(\operatorname{char}\mathbb F_q>2m\), \(G_i(T)\ne0\), \(\deg G_i<2m\), the \(G_i\) are pairwise distinct, and every \(-G_i\) is nonsquare over \(\overline{\mathbb F_q}(T)\). For \(F=T^m+\sum_{r<m}a_rT^r\) uniformly monic of degree \(m\), the factor-degree patterns of \(F^2+G_i\) jointly converge (as \(q\to\infty\)) to independent cycle patterns of uniform permutations in \(S_{2m}\), with \(O_{m,k}(q^{-1/2})\) errors for each finite pattern. The errors are uniform for these degree-bounded families by the standard bounded-complexity finite-field Chebotarev theorem.

**Proof of geometric monodromy.** Work over the algebraic closure \(K\). The curve \(C_i=\{(x,y):y^2=-G_i(x)\}\) is integral: nonsquareness gives irreducibility over \(K(x)\) and hence the polynomial ring. The one-root incidence with \(F(x)=y\) is an affine bundle of dimension \(m-1\) over \(C_i\), since the evaluation constraint has rank one. The two-distinct-root incidence over
\((C_i\times C_i)\setminus\{x=x'\}\) is an affine bundle of dimension \(m-2\), by independence of two evaluations. Both spaces are irreducible. On the nonempty open parameter locus of simple roots, this implies the marginal geometric Galois permutation group is doubly transitive.

We now verify nonemptiness and a discriminant inertia element acting on just one block. Fix an index \(i\) and choose \(a\in K\) avoiding the finitely many zeros of the \(G_j\) and differences \(G_i-G_j\). Pick \(y^2=-G_i(a)\), \(y\ne0\). Impose
\[
 F(a)=y,\qquad F'(a)=-G_i'(a)/(2y).
\]
These two independent conditions define an affine subspace of dimension \(m-2\). They give exactly a double root of \(F^2+G_i\) at \(a\) generically: the triple-root condition involves \(F''(a)\) with nonzero coefficient \(2y\), independent of the previous constraints. For any \(b\ne a\) with \(G_j(b)\ne0\), a repeated root in \(F^2+G_j\) imposes the two analogous value and derivative constraints at \(b\) with finitely many choices of sign. By four-point Hermite interpolation (degree at most 3, valid in our characteristic and \(m\ge4\)), all four conditions are independent. Letting \(b\) vary adds dimension at most one, so this bad locus has dimension at most \(m-3\). For the finite zero set of \(G_j\), a repeated root would in particular require \(F(b)=0\), one independent extra condition. At \(b=a\), all other polynomials are nonzero by the choice of \(a\). Consequently there is a specialization with exactly the prescribed ordinary double root and every other root of all polynomials simple.

Vary the constant coefficient of \(F\) by a parameter \(u\) through this specialization. Locally at the double root, the derivative of \(F^2+G_i\) with respect to \(u\) is \(2y\ne0\) and the second derivative in \(x\) is nonzero. Hensel/Weierstrass factorization gives a quadratic pair whose discriminant has a simple zero in \(u\); the other roots remain unramified. Equivalently the discriminant hypersurface is smooth at this specialization and at the generic point of its local branch this is a simple tame ramification. Its inertia is a transposition in block \(i\) and identity in the others. This is the classical simple-double-root inertia calculation in characteristic different from two, not an inference from just the existence of a repeated root. In particular the discriminants are not identically zero, as used in the incidence argument.

Double transitivity plus a transposition gives the full symmetric group on each marginal, by conjugating that transposition to every pair. The joint geometric group contains the blockwise transposition just exhibited; conjugating by elements whose projection onto that block is arbitrary gives the entire symmetric group on that block with other blocks fixed. Doing so for every \(i\) yields the full product \(S_{2m}^k\).

The arithmetic group is contained in the same product and contains the geometric group, so equality holds and the splitting cover on the squarefree open locus has no extra constant field. The labeling variety of all roots is a finite étale Galois cover there with bounded degree and bounded defining complexity (given fixed \(m,k\)). The standard finite-field Chebotarev theorem (equivalently Lang–Weil on the Frobenius twists of the connected labeling cover; see Entin Theorem 2.2) therefore gives the joint Frobenius-pattern probabilities. Ramified parameters, on a nonzero fixed-degree discriminant polynomial, have proportion \(O_{m,k}(1/q)\) by Schwartz–Zippel. Squarefree Frobenius cycles are precisely the degrees of the irreducible factors. These classical geometric point-counting inputs are explicitly being invoked, not independently reproved. QED.

The shifted joint factor-support PGF consequently converges coefficientwise, uniformly on compact complex sets, to
\[
 \prod_{i=1}^k \frac{\prod_{j=1}^{2m-1}(z_i+j)}{(2m)!}.
\]
Indeed the cycle-count generating polynomial of a uniform permutation of \(N\) letters is \(z(z+1)\cdots(z+N-1)/N!\) (insert a new letter into an existing cycle in \(N-1\) ways, or as a new singleton). Removing the one mandatory factor gives the displayed law. Its zeros lie on the negative real points \(-1,-2,\ldots\) in some coordinate, so any compact strictly inside the distance-one physical tube has a positive minimum modulus. Uniform coefficient convergence then gives finite-field nonvanishing on every such tube for sufficiently large \(q\) with fixed \(m,k\).

**Constant-nonsquare comparison.** For a fixed nonsquare \(-c\), over the algebraic closure the factors are \(F-\alpha,F+\alpha\). The same Hermite argument for the distinct linear-in-\(F\) factors gives geometric \(S_m^2\) for \(m\ge4\): root incidences are now over affine lines, repeated-root interpolation prescribes \(F(a)=\pm\alpha,F'(a)=0\) and avoids other repeated roots, hence gives the individual transpositions. The arithmetic Frobenius coset exchanges the blocks. Its square restricts on one block to the product of the two bijections, which is uniform in \(S_m\) for a uniform element of the coset. Each squared-Frobenius cycle becomes a doubled-length Frobenius cycle in the full set. Using the classical coset Chebotarev theorem (Entin Theorem 2.3 has this wreath-product mechanism) gives limiting shifted factor-count polynomial \(\prod_{j=1}^{m-1}(z+j)/m!\), still zero-free near \([0,1]\) but different from the \(S_{2m}\) prediction. This corrects the naive finite-field analogue of “all irreducible inputs have generic full monodromy.”

## 4. Calibration and interpretation

The verifier checks exact finite height counterexamples (including a deterministic covering choice with one reserved prime per uncovered input and exclusion of CRT translates that are prime powers), exact local factor counts, explicit low-degree finite-field distributions, and nonvanishing certificates for actual finite integer polynomials. Larger finite-field monodromy statements are mathematical derivations relative to the cited classical geometric theorems, not proved by sampling. Neither finite-field theorem proves Poly-UFZT in the integers. The energetic question remains whether actual polynomial-height integer families have persistent coefficient, parity or complex-zero defects. The root-profile formulation deliberately avoids disguising variable discriminant effects as a proof of uniform Chebotarev.
