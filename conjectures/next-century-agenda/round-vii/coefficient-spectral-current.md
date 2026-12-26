# Coefficient-Space Spectral Current Duality (CSSC)

**Origin:** Original precise structural proposal, prompted by the collapse of pointwise determinant approximation. **Status:** open; SSS*-track / speculative impact nomination, not SSS+ certification. The project does not claim to have invented the Fuglede–Kadison determinant, Brown measure, pluripotential theory, or the entropy–determinant correspondence. All general convergence below is conjectural; explicitly labeled reductions and models are unconditional.

## 1. The canonical law

A determinant at a single operator can be catastrophically unstable under passage to finite covers. Instead of trying to repair that individual number, consider the entire projective geometry of the operator's coefficient space.

Let $G$ be a finitely generated residually finite discrete group; let $G_i\triangleleft G$ be a nested chain of finite-index normal subgroups with trivial intersection, $Q_i=G/G_i$, $n_i=|Q_i|$. Let $S\subset G$ be any finite set containing $e$, and $r\ge1$. Define the complex vector space
$$
V=M_r(\mathbb C)^{S},
\qquad
A(X)=\sum_{g\in S}X_g\otimes\lambda_G(g),\quad
A_i(X)=\sum_{g\in S}X_g\otimes\lambda_{Q_i}(\bar g).
$$
All entries of all $X_g$ are independent complex coordinates; no equation between them is imposed. Here $\lambda$ is the left regular representation, and $\tau_r=\operatorname{tr}_r\otimes\tau_G$ uses the **normalized** matrix trace. Put
$$
u_i(X)=\frac{\log|\det A_i(X)|}{rn_i},
\qquad
u(X)=\int_{[0,\infty)}\log t\,d\mu_{|A(X)|}^{\tau_r}(t).
$$
The integral uses the extended logarithmic determinant with $\log0=-\infty$, including an atom at zero, not the convention of omitting its contribution. Thus $u=\log\Delta_{\tau_r}(A)$. Both functions transform as $u(tX)=\log|t|+u(X)$ for $t\ne0$. The coefficient vector $X_e=I_r,\ X_g=0\ (g\ne e)$ has value zero. The determinant of $A_i$ is a nonzero homogeneous polynomial of degree $rn_i$.

Let $D_i$ be its projective zero divisor in $\mathbb P(V)$, with scheme multiplicities. Choose a Hermitian norm on $V$, normalize $dd^c\log|f|$ to be the zero-divisor current of a holomorphic $f$, and put
$$
\mathcal T_{G,S,r}=\omega_{\mathrm{FS}}+
dd^c\big(u(X)-\log\|X\|\big)\quad\text{on }\mathbb P(V).
$$
The difference is homogeneous of degree zero; changing the auxiliary norm changes the two terms by opposite $dd^c$'s. Thus $\mathcal T$ is a canonically defined positive closed $(1,1)$-current in the hyperplane class. The plurisubharmonic (psh) property and well-definedness are established below.

**Conjecture (CSSC).** For every $G,S,r$ as above and every residual normal chain,
$$
\boxed{\lim_{i\to\infty}\frac{[D_i]}{rn_i}
=\mathcal T_{G,S,r}\quad\text{weakly as currents on }\mathbb P(V).}
$$

The one-coordinate case is trivial (identity coefficient only). The claim is that a canonically defined operator-algebraic curvature is the unique algebraic zero-divisor limit, independently of how the finite covers exhaust the group. It predicts a *whole geometric object*, not an approximation rate, nor convergence at individual rational coefficient vectors. Restricting the current or potential to an arbitrary subspace is expressly **not** part of the claim; this distinction is necessary, as §4 proves.

The existing pointwise determinant conjecture is false. This law neither strengthens it nor asks for it with a different tolerance: it replaces a failed zero-dimensional object by a projective geometric one. Whether this replacement merits comparable foundational standing depends on truth and subsequent independent mathematics.

## 2. Unconditional equivalences and analytic foundations

### 2.1 Regularized convergence

For $\eta>0$ set
$$
u_{i,\eta}=\frac{1}{2rn_i}\log\det(A_i^*A_i+\eta I),
\qquad
u_\eta=\frac12\tau_r\log(A^*A+\eta I).
$$
For fixed $\eta>0$, $u_{i,\eta}\to u_\eta$ uniformly on compact coefficient sets.

**Proof.** The norm of $A_i$ and $A$ is at most $\sum_g\|X_g\|$. On a compact set this gives a common bounded spectral interval for $A_i^*A_i$. Approximate $\log(t+\eta)$ uniformly on that interval by real polynomials. For every polynomial, the trace expansion contains finitely many group words coming from $S,S^{-1}$, with scalar coefficients polynomial in $X,\bar X$. Normalized regular traces identify the identity term; every nonidentity word eventually stays nonidentity in the finite quotients because the chain is nested with trivial intersection. So the normalized polynomial traces agree exactly for sufficiently large $i$, uniformly in $X$. The uniform approximation establishes the claim. QED.

For finite $i$, $u_{i,\eta}$ is psh: by Cauchy–Binet the determinant of the positive Gram matrix of the holomorphic rectangular matrix $\binom{A_i}{\sqrt\eta I}$ is the sum of squared absolute values of its maximal holomorphic minors. The uniformly converging limit $u_\eta$ is psh, hence the decreasing limit $u=\inf_{\eta>0}u_\eta$ is psh or identically $-\infty$. At the identity coefficient it is zero, so the latter is excluded. In particular it is locally integrable. This also proves the asserted positivity of $\mathcal T$. For every compact set and fixed $\eta$, $u_i\le u_{i,\eta}$. On the nonempty open dominance chamber
$$
\sigma_{\min}(X_e)>\sum_{g\ne e}\|X_g\|
$$
the singular spectrum is uniformly away from zero on compact subsets. The preceding polynomial argument now applies to the unregularized logarithm; $u_i\to u$ uniformly there.

### 2.2 Three equivalent exact formulations

CSSC is **equivalent** to each of the following:

1. $u_i\to u$ in $L^1_{\rm loc}(V)$.
2. A single scalar height convergence, for the normalized unit ball $B\subset V$ of any fixed Hermitian norm:
   $$
   \frac{1}{\operatorname{vol} B}\int_B u_i\,dV
   \longrightarrow
   \frac{1}{\operatorname{vol} B}\int_B u\,dV.
   $$
3. Vanishing integrated logarithmic tail defect on that ball:
   $$
   \lim_{\eta\downarrow0}\limsup_i
   \int_B (u_{i,\eta}-u_i)\,dV=0 .
   $$

**Proof.** The psh functions $u_i$ have common local upper bounds and value zero at the identity coefficient. By psh compactness any subsequence has an $L^1_{\rm loc}$-convergent further subsequence; the alternative of locally uniform convergence to $-\infty$ cannot hold (use the anchor and the submean property). For a cluster limit $v$, the inequality $u_i\le u_{i,\eta}$ and uniform regularized convergence give $v\le u_\eta$ almost everywhere. Letting $\eta\downarrow0$ yields $v\le u$. It agrees with $u$ on the dominance chamber.

The $L^1_{\rm loc}$ convergence implies current convergence by distributional differentiation and homogeneity (equivalently use local affine charts of projective space, or the radial product coordinates away from zero). Conversely if the currents converge, any cluster limit $v-u$ is homogeneous of degree zero and descends as a distribution to projective space. Its $dd^c$ is zero; it is pluriharmonic and hence constant on compact connected projective space. The dominance chamber fixes that constant at zero. The one-dimensional vector-space case follows directly from homogeneity and the anchor.

If the scalar heights converge, the difference $u-v\ge0$ integrates to zero on $B$, so $v=u$ almost everywhere there. Homogeneity of $v$ follows from $L^1_{\rm loc}$ convergence and scaling; dilating the ball by integer powers of two extends the equality everywhere. Conversely the height follows immediately from local $L^1$ convergence. The logarithmic tail defect is nonnegative. Its integral is the difference of the regularized height, which converges by §2.1, and the unregularized height. Monotone convergence for $u_\eta\downarrow u$ on the ball gives the last equivalence. QED.

Write $m=\dim_{\mathbb C}V$. By radial homogeneity the normalized ball height equals the spherical mean $\int_{\|X\|=1}u_i\,d\sigma$ minus $1/(2m)$, and similarly for $u$. Thus one normalized spherical logarithmic height detects convergence of the entire coefficient-space current. This is an exact reduction, not a heuristic average.

### 2.3 Natural structure of the canonical object

* Changing coordinates on $V$ by an invertible complex linear map transforms $\mathcal T$ by the corresponding projective pullback. In particular a change of norm has no effect. The coefficient **space** is prescribed; the assertion of convergence is not about all its lower-dimensional subspaces.
* For $H\hookrightarrow G$ injective and $S\subset H$, the trace-preserving embedding of group von Neumann algebras gives identical $u$, hence identical canonical currents. If CSSC is true the two finite-cover constructions agree, without selecting special covers. The traces also agree for the induced residual chains on $H$.
* For group-ring matrices over independent groups, tensor products have product singular-value distributions in the normalized tensor-product trace; therefore the extended log-determinant of a tensor product is the sum of its factors (with the obvious convention at determinant zero). On the projective Segre parameter space, the corresponding potentials add and their curvature currents pull back to the sum of the factor currents. This pullback is defined by the additive locally integrable potentials. These identities are unconditional at the infinite-operator level; when CSSC holds they acquire chain-independent algebraic approximants along product chains. No claim is made that arbitrary nonlinear restrictions of approximating currents converge.
* Direct sums of matrices give the rank-weighted sum of normalized log determinants, hence of currents on any common parameter space on which the determinants are not identically zero. Again this identity for the potentials does not license arbitrary slicing of limits.

This is constructive naturality of a spectral invariant; it is not an existence theorem embedding arbitrary objects into a large unrelated moduli space.

## 3. Unconditional exact positive models

### 3.1 Every finitely generated abelian group, every matrix rank, every residual chain

Let $G$ be finitely generated abelian and write $\widehat G$ for its compact character group. Fourier transform gives
$$
u(X)=\int_{\widehat G}\frac1r\log\left|\det\Big(\sum_{g\in S}X_g\chi(g)\Big)\right|d\chi .
$$
The finite quotient expression is the same integral over the character subgroup $\widehat{Q_i}$ with uniform counting measure.

**Proof of CSSC in this case.** For each character $\chi$ the polynomial in $X$ inside the log is nonzero (value 1 at the identity coefficient). It depends continuously on $\chi$ in the finite-dimensional space of polynomials of degree $r$. A locally uniformly convergent sequence of holomorphic functions with nonzero limit has logarithmic absolute values converging locally in $L^1$; this follows from plurisubharmonic compactness and convergence away from the zero set, which has Lebesgue measure zero. Thus the map $\chi\mapsto r^{-1}\log|\det(\sum X_g\chi(g))|$ is continuous into $L^1(K)$ on every compact coefficient ball $K$. Its image is bounded and compact. The Haar measures on $\widehat{Q_i}$ converge weakly to Haar on $\widehat G$: integrate each character of $\widehat G$, i.e. each group element, and use the trivial intersection of the chain. By continuity and compactness of the $L^1(K)$-valued integrand, integration against these measures converges in $L^1(K)$ (approximate by finite-rank continuous partitions of unity). Fubini is justified by the uniform $L^1$ bound. This gives §2.2(1), hence CSSC. QED.

### 3.2 A noncommutative exact calibration on the very group that broke pointwise approximation

Let $G=H_3(\mathbb Z)$, the integral Heisenberg group generated by $a,b$ with central commutator $z$, and use principal congruence quotients $H_3(\mathbb Z/p^j)$, $p$ any fixed prime. Work at scalar rank and support $\{e,a,b\}$:
$$
A(c,\alpha,\beta)=c+\alpha a+\beta b .
$$
**Theorem.** CSSC holds for this specific full independent three-coefficient space, and
$$
u(c,\alpha,\beta)=\log\max\{|c|,|\alpha|,|\beta|\}.
$$

**Infinite side.** In the Heisenberg group crossed-product description take $x=a,\ y=ba^{-1}$, so $A=c+(\alpha+\beta y)x$. For $c\ne0$, Deninger's Heisenberg determinant formula (as used in Kammeyer §3) writes the normalized logarithm, after division by $c$, as the positive part of the torus logarithmic integral of $-(\alpha+\beta y)/c$, averaged also over the central variable. Since this polynomial does not depend on the central variable, Jensen's formula gives $\log|c|+\max(0,\log(\max(|\alpha|,|\beta|)/|c|))$. This proves the claimed value off the hyperplane $c=0$, and the equality as locally integrable psh functions on the whole coefficient space. This argument uses an existing determinant theorem; it is the comparison with algebraic currents that is new here.

**Finite side.** Write $n=p^j$. The central subgroup has order $n$; each central character in the regular representation has normalized dimension $1/n$ (central Fourier projectors have that trace). For a central character of order $q\mid n$, irreducible blocks have dimension $q$; the images $U,V$ of $a,b$ satisfy $UV=\zeta VU$ with $\zeta$ primitive of order $q$. Their $q$-th powers are scalar $u_0 I,v_0 I$ of modulus one. For $q=1$ the formulas below are direct. For $q>1$, the root-of-unity binomial identity gives
$$
(\alpha U+\beta V)^q=(\alpha^q u_0+\beta^q v_0)I.
$$
The trace of every mixed monomial $U^kV^\ell$ vanishes unless both $k,\ell$ are divisible by $q$ (conjugate by $V$ and $U$), hence the traces of the first $q-1$ positive powers of $\alpha U+\beta V$ vanish. Newton identities, including the $q$-th trace, yield
$$
\det(cI+\alpha U+\beta V)=
c^q-(-1)^q(\alpha^q u_0+\beta^q v_0).
$$
Consequently every normalized block potential is
$$
v_{q,u_0,v_0}=\frac1q\log|c^q-(-1)^q(\alpha^qu_0+\beta^qv_0)|.
$$
For $q\to\infty$ with arbitrary unit phases, these converge uniformly on compact subsets of the open set where exactly one of the three coefficient moduli is largest. The possible cancellations at equal moduli are deliberately not estimated pointwise. They form a Lebesgue-null set. The block functions have uniform local psh upper bounds and common anchor $v_{q,u_0,v_0}(1,0,0)=0$. Psh compactness, and equality of any cluster limit on the full-measure strict-dominance set, imply $L^1_{\rm loc}$ convergence to the max potential *uniformly over the phases* as $q\to\infty$ (otherwise a violating sequence of phases has a convergent subsequence of potentials). For bounded $q$, all phases together have uniformly bounded $L^1$ norms by the same compactness argument. The normalized mass of order $q\le M$ is at most $M/n$: the characters have orders powers of $p$, with cumulative count equal to the largest power of $p$ at most $M$ or $n$. First take $M$ large enough that all order $q>M$ block errors are small in $L^1$, then $n\to\infty$. This proves convergence of the full normalized determinant potentials, without any lower bound on near-cancellations at tied coefficients. QED.

**Exact geometric height.** For a uniform vector on the complex unit sphere in $\mathbb C^3$, the three squared absolute coordinates have the uniform simplex distribution. If $M$ is their maximum, its distribution function is zero below $1/3$, $(3t-1)^2$ for $1/3\le t\le1/2$, and $1-3(1-t)^2$ for $1/2\le t\le1$, by elementary inclusion–exclusion of the simplex caps. Integrating $\mathbb E\log M=-\int F_M(t)\,dt/t$ gives
$$
\lim_j\int_{\|X\|=1}u_j\,d\sigma=
\frac12\left(\log\frac83-\frac32\right).
$$
This is an explicit normalized log-height of projective determinant hypersurfaces, independent of $p$. The affine limiting current is supported where two or more maximal moduli tie; in each strict-dominance chamber the max is pluriharmonic. The exact current formula is $dd^c\max(\log|c|,\log|\alpha|,\log|\beta|)$. This is a geometric (tropical in logarithmic coordinates) description of the entire family, not a numerical check at one coefficient.

### 3.3 All residual chains on an infinite-lamp group, surviving a second December 2026 obstruction

Let $H=(\bigoplus_{k\in\mathbb Z}\mathbb Z)\rtimes\langle t\rangle=\mathbb Z\wr\mathbb Z$, with $a$ the generator of the zeroth lamp and conjugation by $t$ shifting the lamps. For **every** residual normal chain of $H$, CSSC holds at scalar support $\{e,t,ta\}$, with
$$
u(c,\alpha,\beta)=\log\max\{|c|,|\alpha|,|\beta|\}
\quad\text{for }A=c+t(\alpha+\beta a).
$$
The same holds for every residual normal chain of any group containing this subgroup with these named elements (restrict the chain; trace and normalized finite regular determinants for operators supported on a subgroup of a finite quotient are unchanged by passing to the larger quotient, which decomposes into cosets).

**Proof.** Put $M=\bigoplus_{\mathbb Z}\mathbb Z$, with shift automorphism $T$. Its dual $K=\mathbb T^{\mathbb Z}$ is endowed with the Haar Bernoulli shift, which is ergodic. Deninger's crossed-product determinant formula for a scalar weighted shift, applied for $c\ne0$ and $|\alpha|\ne|\beta|$, gives the positive part of the logarithmic weight average:
$$
u=\log|c|+\max\left(0,\int_K\log|\alpha+\beta\chi(a)|\,d\chi-\log|c|\right).
$$
The evaluation $\chi(a)$ is a uniform circle variable, so Jensen gives the max formula. The indicated restrictions form a full-measure set; the equality therefore holds for the locally integrable psh potentials.

Let $J_i$ be the finite quotient of $H$ at level $i$, $M_i$ the image of $M$, and $L_i=|J_i/M_i|$ the order of the image of $t$. Write $K_i=\widehat{M_i}$ as a finite subgroup of $K$, with uniform measure $\mu_i$. Residuality implies $\mu_i\Rightarrow\mu_K$ by the character criterion. Conjugation by $t^{L_i}\in M_i$ acts trivially on $M_i$, hence $T^{L_i}=1$ on $K_i$. In fact $L_i\to\infty$: a bounded subsequence would make some fixed nonzero $(T^L-1)a\in M$ vanish along arbitrarily deep quotients, contrary to residuality.

Fourier transform on the finite normal abelian subgroup $M_i$ and use the $L_i$ coset representatives $1,t,\ldots,t^{L_i-1}$. The regular operator $t(\alpha+\beta a)$ breaks into weighted cyclic shift blocks indexed by $\chi\in K_i$, of length $L_i$; their weights are $\alpha+\beta\chi(T^{-k}a)$, with a possible unit phase in the closing step arising from $t^{L_i}\in M_i$. Thus averaging the normalized block logarithmic determinant over only the angle of $c$ gives the exact Jensen expression
$$
\max\left(\log|c|,\ \frac1{L_i}\sum_{k=0}^{L_i-1}
\log|\alpha+\beta\chi(T^{-k}a)|\right).
$$

For fixed complex $\alpha,\beta$ with unequal moduli, set $f(\chi)=\log|\alpha+\beta\chi(a)|$, a continuous bounded function on $K$. Let $P_i$ be the orthogonal projection onto the shift invariants on $L^2(K_i,\mu_i)$ given by full $L_i$-cycle averaging. Let $m_f=\int_Kf\,d\mu_K$. For each fixed positive integer $q$,
$$
\begin{aligned}
\|P_i f-m_f\|_{L^2(\mu_i)}
&=\left\|P_i\left(\frac1q\sum_{k=0}^{q-1}f\circ T^{-k}-m_f\right)\right\|_{L^2(\mu_i)}\\
&\le\left\|\frac1q\sum_{k=0}^{q-1}f\circ T^{-k}-m_f\right\|_{L^2(\mu_i)} .
\end{aligned}
$$
For fixed $q$ the right-hand norm tends to the corresponding Haar norm on $K$, by continuity and weak convergence. The Haar norm tends to zero as $q\to\infty$ by the mean ergodic theorem. Thus full cycle average weights converge in $L^2(\mu_i)$ to $m_f=\log\max(|\alpha|,|\beta|)$. The max function with $\log|c|$ is 1-Lipschitz, so the angle-averaged normalized finite determinant converges for every nonzero $c$ and unequal $|\alpha|,|\beta|$. The average is bounded below by $\log|c|$ and above by $\log(|c|+|\alpha|+|\beta|)$; these bound functions are integrable over a coefficient ball. Integrating also over the angles and radii of $\alpha,\beta$, by dominated convergence we obtain the single mean-height convergence of §2.2. Therefore the full projective current converges, not just the angle average. QED.

**Why this separate model matters.** A recent [18 December 2026 preprint of Shiwei Chen](https://hexagonmath.org/2612.04023v1) claims arbitrary closed sets of log-determinant cluster values for the *fixed* element $1-2t(1-a)$ on cofinal chains of Baumslag's metabelian group $\mathbb Z[X,X^{-1},(1+X)^{-1}]_{\rm add}\rtimes\mathbb Z^2$. The subgroup generated by $a$ (additive 1) and $t$ (multiplication by $X$) is precisely the above infinite-lamp subgroup: the distinct Laurent monomials $X^k$ are integrally linearly independent. Hence the positive theorem in §3.3 applies to the entire independent three-coefficient space on that group, even for the chains implicated in the claimed fixed-vector instability. We rely on the stated group definition, not the correctness of the preprint's cluster-set result, which has not been independently audited here. This is a second, different noncommutative structural validation and a concrete reason to expect that the new current can survive pointwise pathologies.

## 4. Stronger naive laws fail even on an open slice

The 22 December 2026 revision of Kammeyer, [A counterexample to the determinant approximation conjecture](https://arxiv.org/html/2609.15567v2), proves that at $A=1-2a+2b$ on the Heisenberg group and its $3^j$ congruence chain, the infinite determinant equals 2 while the finite ones are at most $5^{1/3}$. This also yields failures of integral torsion approximation in the author's work. Thus one cannot assert that pointwise convergence follows from the existence of a universal current.

**Stronger open-family obstruction (unconditional).** In §3.2 set $p=3$ and consider the two-independent-parameter subspace
$$
A(c,\alpha)=c+\alpha(a-b).
$$
For primitive central characters of order $n=3^j$, constituting exactly $2/3$ of the regular trace, $U^n=V^n=I$ and $(U-V)^n=I+(-1)^n I=0$. Hence the block determinant is $c^n$. For all remaining blocks the determinant per dimension is bounded by $|c|+2|\alpha|$ using the operator norm. If $0<|c|<|\alpha|/2$, we get at every $j\ge1$
$$
\begin{aligned}
u_j(c,\alpha)&\le \frac23\log|c|+\frac13\log(|c|+2|\alpha|)\\
&\le \log|\alpha|+\frac13\log(5/8)
<\log|\alpha|=u(c,\alpha).
\end{aligned}
$$
The last equality is Deninger's formula with $\beta=-\alpha$, or the max formula on this open region where $c\ne0$.

The defect is uniform on an open subset of a two-complex-dimensional coefficient space, so even $L^1_{\rm loc}$ convergence on *arbitrary linear coefficient subspaces containing the identity direction* is false. The full independent three-coefficient version, in contrast, has just been proved. This is why CSSC concerns full coefficient spaces, not arbitrary families and not the composition or pullback of limits to chosen arithmetic points. Full matrix entry independence is similarly an explicit hypothesis, not a theorem that every subspace is safe.

## 5. Conditional implication tree and exact cross-continent predictions

CSSC does not claim RH, Hodge, Langlands, the Yang–Mills mass gap or P versus NP. It is an independent canonical duality axis. We give three precise predictions and a topological identification; the arrows use established theorems with hypotheses, not promises to discover them later.

### 5.1 Complex geometry and nonnormal spectral theory: averaged Brown measures

In the scalar or matrix coefficient space, select a linear coordinate $w$ in the direction $X_e=I_r$. Write $A(w,Y)=wI+B(Y)$ in a linear splitting of $V$. In the $w$ variable, the distributional Laplacian of $u_i(w,Y)$ with the log-potential normalization is the normalized eigenvalue measure of $-B_i(Y)$, and the distributional Laplacian of $u(w,Y)$ is the Brown measure of $-B(Y)$ (Brown's determinant potential characterization). For any smooth compactly supported $w$-test $\varphi$ and smooth compactly supported $Y$-weight $h$, CSSC and integration by parts give
$$
\int h(Y)\!\int\varphi(w)\,d\mu_{-B_i(Y)}(w)\,dY
\ \longrightarrow\
\int h(Y)\!\int\varphi(w)\,d\mu_{-B(Y)}(w)\,dY .
$$
Indeed the difference is a fixed constant times the integral of $(u_i-u)h\,\Delta_w\varphi$. This proves a full distributional convergence statement with arbitrary local averaging of the *other independent coefficient directions*, without asserting pointwise Brown-measure approximation. In particular it bypasses, rather than contradicts, Boschheidgen's 2024 counterexample. It does not imply convergence on every fixed fiber $Y$, nor of the support in Hausdorff distance.

### 5.2 Topology in the current: an unconditional Lelong-number identification

For any coefficient vector $X^0\ne0$ for which $A_0=A(X^0)$ is positive selfadjoint,
$$
\boxed{\quad \nu(\mathcal T_{G,S,r},[X^0])
=\tau_r(\mathbf1_{\{0\}}(A_0)).\quad}
$$
Here $\nu$ is the Lelong number of a positive current (local logarithmic singularity order with $\nu(dd^c\log|w|,0)=1$). The same identity holds for each finite normalized divisor current and the normalized finite kernel dimension.

**Proof.** On a ball of radius $\rho$ around $X^0$, $\|A(X)-A_0\|\le C\rho$. The generalized singular numbers in a finite tracial von Neumann algebra obey $s_t(A(X))\le s_t(A_0)+C\rho$ (the min–max characterization by projections, or the norm perturbation inequality). Thus
$$
\sup_{\|X-X^0\|\le\rho}u(X)\le\tau_r\log(A_0+C\rho I).
$$
On the positive identity perturbation ray $A_0+c\rho I$ for sufficiently small fixed $c>0$, the reverse lower bound on the supremum holds with $c$. For any fixed $b>0$,
$$
\lim_{\rho\downarrow0}\frac{\tau_r\log(A_0+b\rho I)}{\log\rho}
=\tau_r(\mathbf1_{\{0\}}(A_0)).
$$
This follows by dominated convergence against the bounded positive spectral measure: the quotient tends to one at zero and zero at each positive spectral value, and is uniformly bounded for small $\rho$. The radial-sup characterization of the Lelong number of a psh function, with division by the negative $\log\rho$, now proves the asserted equality for $dd^c u$ on $V$. Passing to projective space subtracts a smooth local potential and removes the nonsingular radial factor, leaving the Lelong number unchanged. The finite case is the same proof with normalized matrix trace. QED.

For a finite CW complex with deck group $G$ and $r>0$ cells in degree $k$, let $A_0$ be its (nonzero) combinatorial $k$-Laplacian, a positive matrix over the group ring, and choose $S$ containing its support and $e$. Its normalized kernel dimension is $b_k^{(2)}/r$, by the $\ell^2$ Hodge decomposition. Hence the Lelong number at this canonical Laplacian coefficient point is the normalized $\ell^2$-Betti number. The approximating finite divisors carry the analogous $b_k/(rn_i)$. Ordinary normalized Betti convergence is already known by Lück's theorem; weak current convergence alone does **not** imply convergence of all Lelong numbers. The new prediction of CSSC is that the **entire geometric current embedding these topological numbers** is approximable, including the nonseparated logarithmic spectrum around them. A zero Laplacian can be read at the origin on the affine potential, but it is not a projective point; the stated projective identification omits this degenerate case.

### 5.3 Algebraic dynamics: exact phase-augmented entropy approximation

In the scalar case let $m=|S|$, take one independent central Laurent variable $t_g$ per support element, and choose nonzero integers $c_g$. Define
$$
F=\sum_{g\in S}c_g\,g t_g\in\mathbb Z[G\times\mathbb Z^m],
\qquad
F_i=\sum_{g\in S}c_g\,\bar g t_g\in\mathbb Z[Q_i\times\mathbb Z^m].
$$
The principal algebraic action associated with a group ring element $F$ is the action by duality on $\widehat{\mathbb Z[G\times\mathbb Z^m]/\mathbb Z[G\times\mathbb Z^m]F}$; analogously for $F_i$. Entropies are normalized per group element, and for $G\times\mathbb Z^m$ any sofic approximation is allowed. Residual finiteness implies soficity, as does product with $\mathbb Z^m$.

**Conditional theorem.** If CSSC holds for $(G,S,1)$ and the chain, then
$$
\boxed{\lim_i h_{\rm top}(X_{F_i},Q_i\times\mathbb Z^m)
=h_\Sigma(X_F,G\times\mathbb Z^m).}
$$

**Proof.** Set
$$
R_i(x)=\int_{\mathbb T^m}u_i(e^{x_1+i\theta_1},\ldots,e^{x_m+i\theta_m})\,d\theta,\quad
R(x)=\int_{\mathbb T^m}u(e^{x+i\theta})\,d\theta,
$$
using normalized angles. These are finite convex Ronkin potentials on $\mathbb R^m$: torus averaging of a psh function on $(\mathbb C^*)^m$ gives a torus-invariant psh function, equivalently a convex function of logarithmic modulus. Finiteness everywhere follows by first averaging the identity coefficient angle; the one-variable Brown logarithmic potential gives the integral of $\log\max(e^{x_e},|\lambda|)$ against a probability Brown measure, hence a lower bound $x_e$ and a finite upper bound by the norm estimate. This also proves that the Fourier-direct-integral operators $F,F_i$ have finite extended log determinant, so no trace-mass kernel. The scalar identity direction is essential here.

The conjectured $L^1_{\rm loc}$ convergence yields $R_i\to R$ in $L^1_{\rm loc}(\mathbb R^m)$ by changing to polar coordinates and using bounded Jacobian factors on compact radial annuli. Finite convex functions converging locally in $L^1$ to a finite convex function converge locally uniformly (use the interior bounds on slopes from convexity and averages). Evaluate at $x_g=\log|c_g|$; signs are absorbed by the torus phases. Fourier transform in the central $\mathbb Z^m$ variables and the trace disintegration give
$$
\log\Delta(F_i)=R_i(\log|c_g|),\qquad
\log\Delta(F)=R(\log|c_g|).
$$
The finite quotient group times $\mathbb Z^m$ is amenable and these operators are injective. The Li–Thom / Hayes determinant–entropy theorem identifies its principal action entropy with this normalized log determinant; Hayes' theorem gives the same identity for the sofic infinite group and its injective operator. This proves the assertion. QED.

This is convergence for an entire canonical independent-phase extension, not an integer-specialization claim for the untagged element $\sum c_g g$. The new geometric current therefore has a sharp dynamics prediction, on top of the averaged nonnormal spectrum and topological singularity interpretation. It does not solve general torsion growth, determine the full motivic Galois group, or restore the already false unaveraged approximation law.

## 6. The post-proof century test

Suppose an AI proves CSSC tomorrow. Three mathematically defined new research axes remain; the proof would deliver a universal input object for them, not an automatic complete theory.

1. **A geometry of determinant currents.** Every residual group and finite coefficient space would acquire a computable-from-covers canonical projective current, with chart independence, tensor identities, naturality under group embeddings and exactly defined Ronkin potential and Lelong singularities. Classify its supports, singularities, integer/rational strata, tropical regions, interactions under representations and natural parameter maps. Quantify approximation of smoothed currents, and ask under which hypotheses intersections or higher characteristic currents can be formed. The latter are not automatic because wedge products of singular currents need extra hypotheses.
2. **A geometry of spectral resonance.** The theorem supplies a stable multivariate potential where individual spectral approximation can fail on entire subspaces. The next problems are to classify the subspaces on which the curvature approximation commutes with restriction, distinguish algebraic monodromy and systematic nonnormal small-singular-value phenomena, and compute averaged Brown spectra. Develop criteria for genuine pullback continuity instead of assuming all restrictions, with the proved Heisenberg defect as a test.
3. **A canonically regularized topology–entropy calculus.** The current identifies $\ell^2$-Betti numbers at Laplacians and predicts phase-augmented entropy convergence. Form families of cellular coefficients and investigate potential invariants of presentation changes, torsion defects, universal phase extensions, and which additional data recover specialization to ordinary topological torsion or entropy. The relation to original torsion growth remains an independent question.

These are independent of the speed of proof search. The conjecture is a claim about existence and exact equality of geometric invariants, not the difficulty of proving a predetermined scalar conjecture. The prospective program could occupy decades, but no proof guarantees a hundred-year lifespan.

## 7. Literature firewall and most dangerous attack

* [Kammeyer 2026, revision 22 December](https://arxiv.org/html/2609.15567v2), §§1–4: pointwise determinant approximation is explicitly false on the Heisenberg group; integral torsion growth failures are discussed. §3 uses Deninger's formula, which is an input to §3.2 here. Do not describe those earlier results as original.
* [Shiwei Chen, Arbitrary closed cluster sets for log determinants on cofinal chains in Baumslag’s metabelian group](https://hexagonmath.org/2612.04023v1), 18 December 2026 preprint: claims arbitrary fixed-element cluster sets and additional cofinal-net results; §3.3 above establishes the independent-coefficient model using the named subgroup, not relying on acceptance of the preprint. Its fixed-element phenomena do not by themselves refute CSSC.
* [Boschheidgen, On limit eigenvalue distributions associated to residual chains of groups](https://mathjournals.org/jot/2024-092-002/2024-092-002-006.html) (2024): Brown-measure approximation fails in general; abelian cases hold. Our full coefficient-space current differs from fixed-operator Brown measure convergence, as the open-slice obstruction emphasizes.
* [Deninger, Determinants on von Neumann algebras, Mahler measures and Ljapunov exponents](https://arxiv.org/abs/0712.0667): crossed-product determinant results for Heisenberg operators. [Li–Thom, Entropy, Determinants, and L2-Torsion](https://arxiv.org/abs/1202.1213) and [Hayes, Fuglede–Kadison Determinants and Sofic Entropy](https://arxiv.org/abs/1402.1135), Theorem 1.1: the determinant–entropy connection is established; the new prediction is convergence of the independent-phase family entropies, not that connection itself.
* [Fack–Kosaki, Generalized s-numbers of τ-measurable operators](https://journals.msp.org/mscand/article/download/802/801/833): generalized singular-value machinery. Standard Poincaré–Lelong, psh compactness and basic Ronkin convexity are also inputs; no claim of inventing them.
* Literature search (27 December 2026) with coefficient space, divisor currents, pluripotential and approximation terms did not locate the exact projective full-independent-coefficient limit or the height/current equivalence as a stated conjecture. Absence of a search match is not a proof of priority. If an exact formulation or proof is found, the origin/grade must be corrected.

**Kill test:** build a residual finite group and finite full independent support (or rank) whose normalized spherical heights stay strictly below the canonical infinite height along some subsequence. Equivalently produce persistent mass of extremely small singular values in a *positive-measure region of the full coefficient space*, large enough to violate the integrated logarithmic tail criterion of §2.2. A counterexample on any tied family, or even all rational points, is insufficient by itself. A promising attack is to find a nonnormal group-ring pencil whose finite-dimensional cancellations are structural and persist under generic coefficient variations, rather than the phase-tie mechanism in the Heisenberg model. Conversely, prove the exact averaged tail criterion by a uniform mechanism controlling determinants of group-ring pencils; regularized moment convergence alone cannot do so.

**Honest level:** speculative SSS*-track, selected as this round's single original research target. We have rigorous equivalences, new exact models and conditional reductions across complex geometry, operator algebras, topology and dynamics. There is no proven implication to one of the seven Clay problems, and no demonstration that this program surpasses them. A completely new solution of the conjecture or a broadly accepted obstruction mechanism would be needed before elevating its status. This is deliberately a qualitative canonical *replacement* after a foundational approximation conjecture failed, not a new numerical bound on the old false statement.
