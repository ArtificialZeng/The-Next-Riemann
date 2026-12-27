# Complete quadratic-subfield residue-kernel classification

This strengthens the explicit weighted construction and finite kernel calculations in finite-field-audit.md to a theorem in **every** square binary field. It supplies an exact optimality result within all projective subfield lines, without pretending to solve the unrestricted pole-set minimum.

**One classical external input:** Simeon Ball's 2003 finite-field direction theorem, Theorem 1.1 in [The number of directions determined by a function over a finite field](https://web.mat.upc.edu/simeon.michael.ball/hassedirection.pdf) ([journal DOI](https://doi.org/10.1016/j.jcta.2003.09.006)), is used explicitly in §3. We use only the case strictly below half the possible slopes; the exceptional binary case of exactly $q/2+1$ slopes is not reached. The recent 2026 article [Functions determining few direction: the final missing case, arXiv:2610.28002](https://arxiv.org/abs/2610.28002) concerns that exceptional case and is **not** an input. All other steps below are elementary exact algebra.

## 1. A moment identity for arbitrary finite poles in a square field

Let $q=s^2$, $s=2^m$, $m\ge2$, and $K=\mathbb F_q$. Given a set $A$ of $h$ distinct finite poles with residues $c_a\in K$, define the finite-domain trace
$$
b(x)=\operatorname{Tr}_{K/\mathbb F_2}\sum_{a\in A}c_a(x-a)^{-1}
$$
using inverse zero defined as zero at the poles. The pole-extension convention is used only for the following polynomial identity; the original observation is on the punctured projective line.

For every integer $0\le k\le q-1$,
$$
\sum_{x\in K}x^k b(x)
=\sum_{a\in A}\sum_{\substack{0\le j<2m\\\text{bit }j\text{ of }k=1}}
          a^{k-2^j}c_a^{2^j}.
\tag{1}
$$
Here $0^0=1$, including for $k=0$. To prove it, expand the trace as $\sum_j c_a^{2^j}(x-a)^{q-1-2^j}$; every exponent is positive for $q\ge4$, so this is also valid at $x=a$. Put $u=x-a$ and expand $(u+a)^k$. Summing $u^l$ over the field gives zero unless $l>0$ is divisible by $q-1$, in which case the sum equals $1$ in characteristic two. The possible exponents $q-1-2^j+i$ for $0\le i\le k$ lie strictly between zero and $2(q-1)$, so only $i=2^j$ survives. Its binomial coefficient is the $j$-th binary digit of $k$, by the elementary expansion of $(1+T)^k$ as the product of the selected $(1+T^{2^j})$. This proves (1).

Define $s$-by-$h$ matrices $V,D$ with columns indexed by $a$ and rows $0\le i<s$:
$$
V_{i,a}=a^i,\qquad
D_{i,a}=\sum_{\substack{0\le j<m\\i_j=1}}a^{i-2^j}c_a^{2^j}.
$$
The second matrix is a weighted Hasse-derivative map; the row at $i=0$ is zero. Let $M^\dagger=(M^{(s)})^T$ denote entrywise relative Frobenius followed by transpose. By writing $k=i+sl$ in (1), the assertion $b(x)=0$ off $A$, $b(a)=e_a\in\mathbb F_2$ on $A$ is equivalent to the matrix identity
$$
\boxed{D V^\dagger+V D^\dagger=V\,\operatorname{diag}(e_a)\,V^\dagger.}
\tag{2}
$$
Indeed, the low binary digits of $k$ yield $D V^\dagger$ at $(i,l)$, and the high bits yield $V D^\dagger$. Conversely (2) gives every power moment of $b$ equal to that of the function supported at $A$ with values $e_a$. The $q$-by-$q$ Vandermonde matrix on *all* field elements (rows $0,\ldots,q-1$) is invertible, so equality of moments implies equality of the functions.

When $h\le s$, $V$ has full column rank. Projecting the left-hand side of (2) to the quotient by $\operatorname{im}V$ and using that $V^\dagger$ has full row rank, one gets $D=VL$ for a unique $h$-by-$h$ matrix $L$. Cancelling the full-rank factors gives the exact certificate
$$
\boxed{D\in V\operatorname{Mat}_{h\times h}(K),\quad
L+L^\dagger=\operatorname{diag}(e_a),\ e_a\in\mathbb F_2.}
\tag{3}
$$
This criterion is necessary and sufficient for pointwise trace collapse on the native finite complement with the specified zero-extension values. It includes zero residues when we test collapse on a prescribed larger puncture set. It is an algebraic alternative to the raw $q-h$ evaluation equations. It does not *by itself* imply an algorithmic circuit-security theorem.

**Corollary: an elementary native lower bound independent of Weil.** Assume all $h$ residues are nonzero and $1\le h\le s/2$. Fix a pole $a\in A$ and form
$$
P(X)=(X-a)^{s/2-1}\prod_{b\in A}(X-b).
$$
Its degree is at most $s-1$, and its coefficient row annihilates $V$ because it vanishes on all poles. But its pairing with the $a$-column of $D$ is
$$
\sum_{j=0}^{m-1} c_a^{2^j}\partial^{[2^j]}P(a)
=c_a^{s/2}\prod_{b\ne a}(a-b)\ne0,
$$
since $P$ has vanishing order exactly $s/2$ at $a$ and no higher $2^j$ occurs in the row range. This contradicts $D=VL$. Hence a native full-parity collapse on a finite pole set needs $h\ge s/2+1$ without using the Weil estimate. If the original configuration includes infinity, transport an unmarked point to infinity and subtract the resulting additive constant to use this finite-pole argument. This is a second proof of the same integer lower bound, not a stronger unrestricted numerical bound.

## 2. Specialization to the complete subfield

Now take $A=H=\mathbb F_s$ with arbitrary possibly zero residues $c_a$. The square Vandermonde $V$ is invertible. Let
$$
T_m(z)=\sum_{j=0}^{m-1} z^{2^j}.
$$
The cardinal polynomials on $H$ are $\ell_a(X)=1+(X-a)^{s-1}$. Expressing $D=VL$ in this dual interpolation basis,
$$
L_{a,b}=\sum_{j=0}^{m-1}c_b^{2^j}\,\partial^{[2^j]}\ell_a(b).
$$
All binomial coefficients of $(X-a)^{s-1}$ are one in characteristic two. Since $s-1-2^{m-1}>0$ for $m\ge2$, $L_{a,a}=0$. For $a\ne b$ use $(b-a)^{s-1}=1$ to get the explicit formula
$$
L_{a,b}=T_m(c_b/(a+b)).
$$
Thus the kernel condition $b(x)=0$ on $K\setminus H$ forces $e_a=0$ for **every** $a\in H$ under the zero-inverse convention, and becomes
$$
T_m(c_b/(a+b))=T_m(c_a/(a+b))^s
\quad(a\ne b).
\tag{4}
$$
Apply the additive polynomial $z\mapsto z^2+z$ to (4). Since $T_m(z)^2+T_m(z)=z^s+z$ and the denominator lies in $H$, every $c_a$ has the **same relative trace**
$$
w=c_a+c_a^s\in H.
$$
Choose $c\in K$ of relative trace $w$ and put $r(a)=c_a-c\in H$; choose $\alpha\in H$ such that $\alpha^2=w$. Then (4) is equivalent to
$$
\operatorname{Tr}_{H/\mathbb F_2}
\frac{w+r(a)+r(b)}{a+b}=0.
\tag{5}
$$
Indeed, use the $s$-Frobenius identity and combine the two $T_m$ values, whose sum has argument in $H$. Now put $v(a)=r(a)+\alpha a^{s/2}$. For $t=a+b\ne0$, $\alpha t^{s/2-1}$ squares to $\alpha^2/t=w/t$. Trace is invariant under squaring, so the two contributions cancel in (5). The exact remaining condition is the finite-geometric slope restriction
$$
\boxed{\operatorname{Tr}_{H/\mathbb F_2}
\frac{v(a)+v(b)}{a+b}=0
\qquad\text{for all }a\ne b.}
\tag{6}
$$

## 3. Direction rigidity forces the complete kernel

The slope set of the graph of $v:H\to H$ lies in the trace-zero hyperplane of $H$, which has $s/2$ elements. Apply Ball's Theorem 1.1 after translating the graph to contain the origin. In its notation, the possible direction counts for a nontrivial graph are at least $(s+3)/2$ in the generic case, or at least $s/t+1$ for a power $t$ of the characteristic associated to the multiplicities of intersections. The case $t=2$ would have at least $s/2+1$ directions. With at most $s/2$ directions, either the graph is a line (one direction) or the remaining case has $t>2$ and the graph is affine-linear over the indicated subfield of $H$. In either case $v-v(0)$ is additive over $\mathbb F_2$. This uses the published classical direction theorem, not the 2026 exceptional-case result.

Every additive map on $\mathbb F_s$ has a unique linearized polynomial representation
$$
v(X)=v(0)+\sum_{j=0}^{m-1}\beta_j X^{2^j},\quad\beta_j\in H.
$$
Indeed these polynomials give additive maps and their evaluation is injective by the degree bound $2^{m-1}<s$; there are $s^m=2^{m^2}$ of them, the exact cardinality of the $\mathbb F_2$-linear endomorphisms of $H$.

Apply (6) to $(a,b)=(t,0)$:
$$
0=\operatorname{Tr}_{H/\mathbb F_2}
\sum_{j=0}^{m-1}\beta_j t^{2^j-1}\qquad(t\in H^\times).
$$
Reduce the trace polynomial as a function on $H^\times$ modulo $X^{s-1}-1$. The exponent $2^j-1$ for $1\le j<m$ is represented by an $m$-bit word consisting of $j$ consecutive ones and $m-j$ consecutive zeros. Multiplication by $2$ modulo $s-1$ cyclically shifts these bits. Its orbit length is $m$ (the unique cyclic zero-to-one transition precludes a shorter period), and the orbits for different $j$ are disjoint by Hamming weight. Therefore its trace term contributes $m$ independent coefficients $\beta_j^{2^i}$ at distinct nonzero exponents, uncontaminated by any other $j$. The reduced polynomial of degree at most $s-2$ is zero on $s-1$ distinct points and hence identically zero. It follows that all $\beta_j=0$ for $j>0$, and $\operatorname{Tr}(\beta_0)=0$.

Combining with the definitions of $v,r$ and absorbing $v(0)\in H$ into $c$, we obtain:

**Theorem (full quadratic-subfield kernel).** For every $m\ge2$, the complete $\mathbb F_2$-linear residue kernel on $H=\mathbb F_{2^m}$ in $K=\mathbb F_{2^{2m}}$, defined by trace zero of $\sum_{a\in H}c_a/(x-a)$ for every $x\notin H$, consists exactly of
$$
\boxed{c_a=c+\beta a+\alpha a^{s/2},\qquad
c+c^s=\alpha^2,\quad \alpha,\beta\in H,\quad
\operatorname{Tr}_{H/\mathbb F_2}\beta=0.}
$$
Sufficiency is proved directly in finite-field-audit.md (also follows from the reversible matrix/slope equivalences). Its dimension is exactly $3m-1$, for every $m$, not only the five exhaustively tested fields. Every nonzero vector has support $s$ or $s-1$, and the count with support $s-1$ is $s(s/2-1)$.

**Corollary (exact restricted threshold).** Among all native distinct simple-pole sets contained in any projective $\mathbb F_s$-subline of $\mathbb P^1(K)$, the minimum number supporting full constant parity is exactly $s-1$ for $m\ge2$. For the standard finite subfield, extend the residue vector by zeros on omitted subfield points; native collapse implies trace zero on $K\setminus H$ after subtracting the constant (the value at infinity). The theorem forces support at least $s-1$, and the weighted construction attains it. For an arbitrary projective subline that is a $\mathrm{PGL}_2(K)$ image of $\mathbb P^1(H)$, if the support has $\le s$ points then choose a missing subline point and transport it to infinity by such a projective change, placing every marked pole in the finite subfield. A coordinate transformation changes the simple-pole marks by nonzero residues and additive constants; constant parity on the good domain is invariant. (A support of $s+1$ is already larger.) The exact threshold over completely arbitrary pole sets of $K$ remains open between $s/2+1$ and $s-1$.

This solves the all-$m$ subfield kernel classification raised by the finite experiments. It is not a priority claim for the broader finite-geometric direction theorem or for rational trace-code theory. The new bridge here is the explicit finite-field moment identity, Hermitian Vandermonde criterion and trace-zero slopes; the classical direction theorem closes the linearity step.

## 4. A genuinely stronger global native lower bound via semilinear dynamics

The Hermitian criterion gives more than the Weil estimate. The following argument is elementary and does not use Ball's theorem. For $s=2^m$, $q=s^2$, $m\ge2$, let $h$ be the native support of any exact constant parity of distinct simple poles. Then
$$
\boxed{h\ge \frac s2+
\left\lceil\frac{1+\sqrt{8s-15}}8\right\rceil.}
\tag{7}
$$
This strengthens the old $s/2+1$ bound by order $\sqrt s=q^{1/4}$ for large $s$.

**Proof.** The claim is trivial if $h\ge s$, and the preceding elementary lower bound gives $h>s/2$. Apply a projective change to place an unmarked point at infinity, subtract the constant there, and take all finite poles with nonzero residues. Write $h=s/2+r$, $1\le r<s/2$. We need only treat $r<s/4$, because $s/4$ already dominates the right-hand correction in (7) for $s\ge4$ (substitute $r=s/4$ into $4r^2-r+1-s/2=s^2/4-3s/4+1\ge0$). Let
$$
F(X)=\prod_{a\in A}(X-a),\qquad \deg F=h.
$$
For each $r+1\le j\le s/4$, put $k=s/2-j\ge s/4$ and consider $P(X)=(X-a)^kF(X)$. Its degree is $s+r-j\le s-1$. Its coefficient row annihilates $V$, so it also annihilates $D$ by (3). At $a$ its vanishing order is $k+1>s/4$, hence of the Hasse derivatives of order $1,2,\ldots,s/2$ that are powers of two, only the one of order $s/2$ can be nonzero. The pairing with the $a$-column of $D$ reduces to $c_a^{s/2}F^{[j]}(a)$. Since $c_a\ne0$, we have $F^{[j]}(a)=0$ for every pole $a$. The polynomial $F^{[j]}$ has degree $<h$ and hence is identically zero.

Thus all Hasse derivatives $F^{[j]}$ for $r+1\le j\le s/4$ vanish. By the binary expansion of $(X+T)^i$, each monomial $X^i$ whose binary representation contains the bit pattern of any such $j$ has zero coefficient in $F$: its contribution to $F^{[j]}$ cannot cancel a different degree. In particular every exponent $r+1\le i\le s/4$ is excluded by $j=i$, and every exponent $s/4<i<s/2$ is excluded by $j=s/4$. The degrees between $s/2$ and $h=s/2+r$ have only their lower $r$-range left. It follows that
$$
F(X)=X^{s/2}A_0(X)+B_0(X),\quad
\deg A_0=r,\quad \deg B_0\le r.
$$

Let $g=\deg\gcd(A_0,B_0)$ (with the usual convention if $B_0=0$), so at most $g$ roots of $F$ are shared zeros of the two small factors. On every other root $x$, $A_0(x)\ne0$ and
$$
x^\sigma=R(x),\quad
\sigma:z\mapsto z^{s/2},\qquad R=B_0/A_0
$$
in characteristic two. Cancel the common factor; the rational degree of $R$ is at most $r-g$. Applying $\sigma$ to the equation gives $x^{\sigma^2}=R^\sigma(R(x))$, where $R^\sigma$ applies $\sigma$ to coefficients. This evaluation is defined: the original denominator at $x$ is nonzero and remains nonzero after Frobenius. Since $\sigma^2$ is exponent $2^{2m-2}$ and raising to the fourth power in $K$ yields $x^{2^{2m}}=x$, each such root is a solution of
$$
x=(R^\sigma(R(x)))^4.
$$
If $R$ is nonconstant of rational degree $v\ge1$, the right-hand rational map has degree $4v^2$ (degrees multiply under composition, including the fourth-power inseparable map). It cannot equal the identity rational function of degree one. Clearing its denominator gives a nonzero polynomial of degree at most $4v^2+1$, so there are at most that many finite solutions. If $R$ is constant, there is at most one solution. Including the common roots,
$$
h\le g+4(r-g)^2+1\le4r^2+1.
$$
The last inequality holds for integers $0\le g\le r$, $r\ge1$ since $g(1-8r+4g)\le0$. Substituting $h=s/2+r$ gives $4r^2-r+1-s/2\ge0$, hence (7). $\square$

The new global interval in square binary fields is thus
$$
\frac s2+\left\lceil\frac{1+\sqrt{8s-15}}8\right\rceil
\le N_{\min}(s^2)\le s-1
\qquad (s=2^m,\ m\ge2).
$$
For $q=64$ the upper edge improves further to $6$ by the exact projective-normalized classification below. The global asymptotic minimum remains unsolved; this lower bound does not reach $s-1$. The argument isolates a semilinear rational-dynamical constraint on a hypothetical near-Weil-minimal pole divisor. It is an attack on the *collapse threshold*, not a proof of circuit pseudorandomness.

## 5. An exact unrestricted small square field: $N_{\min}(64)=6$

The lower bound excludes $h<5$ for $q=64$. We exhaustively test all possible native configurations with $h=5,6$ after a PGL2 normalization, using small_threshold_test.py. Every marked set of size at least three has three distinct poles that can be mapped to $0,1,\infty$. The remaining $h-3$ poles are a subset of the other 62 finite field points, and transformed marks retain independent arbitrary nonzero residues plus constants. Over the normalized domain, detecting any constant parity is a homogeneous binary linear problem: columns consist of the constant-one vector and the $6$ absolute-trace evaluation columns for each residue. For each normalized set, restrict the packed columns to its exactly punctured domain, compute exact binary kernel, and for a nonzero kernel combination insist on all residues nonzero. This is exhaustive for the actual constant-parity problem, not an enumeration of selected weights.

Results:
- $h=5$: all $\binom{62}{2}=1891$ normalized sets have trivial kernel. No collapse.
- $h=6$: of $\binom{62}{3}=37820$ normalized sets, $37760$ have trivial kernel; $60$ have one-dimensional kernel and each nonzero vector has full support. The 60 normalized sets form three PGL2 orbits (20 representatives per orbit in this enumeration); adjoining the field Frobenius action fuses these into one semilinear orbit.
- Example in $K=\mathbb F_2[T]/(T^6+T+1)$ encoded by binary coefficient vectors: ordered poles $(0,1,\infty,2,22,28)$, residues $(41,29,53,58,26,29)$, additive constants zero. Infinity uses the linear function $53x$. The direct trace-sum check gives zero at **all 59** native good points. The packed linear evaluation is independently checked by direct field arithmetic for this witness.

Thus $N_{\min}(64)=6$, strictly below the subfield-restricted threshold $s-1=7$. For $q=4$ the unweighted subfield construction and the Weil lower bound give $N_{\min}(4)=2$; for $q=16$ the weighted construction and lower bound give $N_{\min}(16)=3$. The $q=64$ result is an exact finite computation with a reproducible exhaustive certificate. The three exceptional projective orbits may motivate a more general family beyond quadratic subfield lines, but no extrapolation of this finite example to the CFDA interior is made.
