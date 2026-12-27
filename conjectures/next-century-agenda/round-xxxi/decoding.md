# Subfield decoding: exact quadratic attack, Boolean monomial counts and actual Macaulay degree falls

This is the Phase-3 continuation of Round XXX's trace-logarithmic-derivative attack. It contains genuine decoding algorithms in special regimes and exact experiments, not a purported algebraic circuit lower bound. No interior asymptotic counterexample is claimed.

## 1. Subfield model and the basic scale correction

Let $H=\mathbb F_{2^m}\subset K=\mathbb F_{2^d}$, $n=d/m$, $Q_H=2^m$. Take poles $a$ in $H$ and residues $r_a\in H^\times$; subtract public offsets. For $x\notin H$ write
$$
P_x(T)=\prod_{j=0}^{n-1}(T-x^{Q_H^j}),\qquad
y_a=\operatorname{Tr}_{H/\mathbb F_2}\left(r_a\frac{P_x'(a)}{P_x(a)}\right).
$$
The monic polynomial determines at most one relative Frobenius orbit, of at most $n$ points, including multiplicity. On a truncated list of poles, the same equation is valid for any good affine point, even when its relative characteristic polynomial is not irreducible. If $x$ comes from a proper subfield with even multiplicity in its relative characteristic polynomial, its logarithmic derivative vanishes (hence all these fixed-residue output bits are zero). Such a subfield has at most $2^{d/2}$ points and there are at most $d$ proper subfields of $K$, so the total mass of proper-subfield affine points is at most $d\,2^{-d/2}$ before the small puncture correction. This is a genuine collision/leakage feature but far below the proposed error, not a core attack by itself.

A *complete* $H$ experiment has $N=2^m$ coordinates and fits the core only when $m\le\sqrt d$, equivalently $n\ge\sqrt d$. Tests of fixed relative degree $n=2,3,4$ over entire growing subfields are **outside** the asymptotic core. A truncated set can fit the core, but complete-domain periodicity or Walsh algorithms do not automatically survive truncation.

## 2. A concrete exact attack for quadratic relative degree

**Theorem.** For $n=2$, $Q_H>36$, all of $H$ observed, and a single fixed nonzero residue $r$ at every pole, there is a deterministic $O(Q_H\,\mathrm{poly}(m))$ Boolean-operation algorithm recognizing the full generated word and reconstructing its quadratic characteristic polynomial (or the known infinity word). This is an upper attack cost, not a lower bound.

A finite good point has irreducible $P_x(T)=T^2+bT+c$, $b\ne0$, and the observed function is
$$
y(a)=\operatorname{Tr}_H\frac{rb}{a^2+ba+c}.
$$
It has period $b$. If $h\notin\{0,b\}$ were an additional period, the rational sum
$$
\frac{rb}{P_x(a)}+\frac{rb}{P_x(a+h)}
$$
would have trace zero on all $H$ and four distinct simple geometric poles (a common root would force $h=0$ or $b$). The cover is connected and genus three by Riemann–Hurwitz. Its complete projective character sum has magnitude at most $6\sqrt{Q_H}$ and the good affine sum differs by the infinity contribution, at most one. Since binary $Q_H>36$ means $Q_H\ge64$, $Q_H>6\sqrt{Q_H}+1$, a contradiction. Thus the period group is exactly $\{0,b\}$. Compute the Walsh transform of the complete sign word under the additive vector-space structure of $H$. Its nonzero support's annihilator is exactly the period group (by Fourier inversion and sign invariance under translation). Find $b$ by binary linear algebra in $O(Q_H\,\mathrm{poly}(m))$ time.

For known $b$, put $s=c/b^2$, $t=(a/b)^2+a/b$. Irreducibility is $\operatorname{Tr}_H s=1$, and $t$ ranges two-to-one over the trace-zero hyperplane $V$. Fix $s_0$ of trace one; $s=s_0+v$ for a unique $v\in V$. Then $y$ on $V$ is a translate of the known template $t\mapsto\operatorname{Tr}_H((r/b)/(t+s_0))$. Compute the Walsh cross-correlation with that template on $V$ to find the shift; uniqueness follows from disjoint root sets for distinct constants $c,c'$ and the same four-simple-pole Weil bound. Verify every coordinate, irreducibility, and the recovered coefficients; include the separate infinity word (all zero after removing offsets). A nonfinite invalid word is rejected if the candidate period group, shift, or final verification fails. This gives a counted exact decoder in the stated time. Field operations, Walsh butterflies and linear algebra suffice; choosing a template $s_0$ of trace one can be done by scanning the $m$ basis elements.

For full subfield quadratic degree $N=2^{d/2}$, both access and this cost are beyond the core. It does not answer truncated observations. The upper algorithm is stronger than generic search on all $K$, and motivates inspecting similar special patterns at growing relative degree.

## 3. Exact equation degree and two honest monomial counts

Write a generic monic polynomial $P(T)=T^n+\sum_{j=0}^{n-1} c_jT^j$ using $d=nm$ bits. Extend the inverse at zero by zero and define
$$
F_a(c)=\operatorname{Tr}_H(r_aP'(a)\operatorname{inv}(P(a))),\qquad
Z_a(c)=\mathbf1[P(a)=0].
$$
The algebraic relaxation uses $F_a(c)+y_a=0$, $Z_a(c)=0$. These conditions by themselves do not require irreducibility or ensure a relative orbit, but any actual finite good seed's polynomial satisfies them.

**Exact degree.** For $m\ge2,n\ge2$ the affine map $c\mapsto(P(a),P'(a))$ is onto $H^2$, since $c_0,c_1$ control the two components independently. The inverse coordinate functions $\operatorname{Tr}_H(v U^{2^m-2})$ for $v\ne0$ have exact Boolean degree $m-1$: the upper bound follows from writing $U^{2^m-2}$ as product of its $m-1$ Frobenius powers. For the lower bound, a Boolean polynomial of degree at most $m-2$ written using the linear trace coordinates on $H$ expands in the univariate basis to exponents of binary weight at most $m-2$ (reduce positive exponents modulo $2^m-1$: cyclic carrying of ones cannot raise binary weight). But
$$
\operatorname{Tr}_H(v U^{2^m-2})=\sum_{i=0}^{m-1}v^{2^i}U^{(2^m-2)2^i}
$$
reduces to $m$ distinct cyclic one-zero exponents of binary weight $m-1$, all coefficients nonzero. Uniqueness of degree-$<2^m$ function representation forces the lower bound. Extracting a coefficient of a bit of $V$ in $\operatorname{Tr}_H(r_a V\operatorname{inv}(U))$ now gives degree $m-1$ in $U$, and thus the entire trace equation has exact degree $m$. The zero indicator on $H$ is a product of its $m$ independent zero-bit indicators, also exact degree $m$. Affine-surjectivity preserves degrees (restrict to an affine section). The case $m=1$ separately uses inverse of the bit equal to itself, not the exponent-zero convention.

**Equation-count theorem (naive linearizations, not computational lower bound).** For every proper subfield with $1\le m\le d/3$ and $N\le2^m$,
$$
V_m=\sum_{j=0}^m\binom dj\ge\binom dm
=\prod_{i=0}^{m-1}\frac{d-i}{m-i}\ge(d/m)^m=n^m.
$$
Hence $V_m/N\ge(n/2)^m\ge(3/2)^m$; if also counting each root-free equation, the ratio to $2N$ is at least half that. This is exponential in **$m$**, not necessarily in $d$ (at fixed $m$ the ratio is a polynomial in $d$, and at $m=1$ it is linear).

For the Frobenius-product expansion in the **field-coefficient slots**, $P(a)^{-1}=\prod_{j=1}^{m-1}P(a)^{2^j}$ on nonzero denominators. For a nonzero pole $a$, each factor includes all $n$ coefficient slots and the monic constant; the derivative factor contains at least $\lfloor n/2\rfloor$ of the unknown coefficient slots. The raw ordered expansion has at least $\lfloor n/2\rfloor n^{m-1}\ge n^m/3$ coefficient-slot products, prior to cancellations and identifications, and a comparable upper count if the monic constant is ignored in that accounting. Including constant choices gives $(n+1)^{m-1}(\lfloor n/2\rfloor+1)$ rather than a universal exact asymptotic $n^m$. Thus the $N$ equations are exponentially fewer in $m$ than the formal products as well (factor $\ge(n/2)^m/3$). The pole $a=0$ is special with many zero terms, and different products may coincide, vanish after trace, or be related by the Boolean quotient. **It would be false to assert a lower bound of $n^m$ on the irreducible monomial support of every equation or any representation.** In fact in per-pole affine coordinates $(P(a),P'(a))$ it is a function of $2m$ bits and has a short arithmetic circuit. The requested “linearization barrier” is correct as a dimension/expansion comparison, not as a proof of decoding complexity.

For a standard Boolean Macaulay linearization, multiply both equations per pole by all squarefree monomials of degree at most $D-m$. Before dependencies and zero rows there are
$$
M_D=2N\sum_{j=0}^{D-m}\binom dj,\qquad V_D=\sum_{j=0}^D\binom dj.
$$
For $m\le D<d/2$,
$$
\frac{M_D}{V_D}
\le\frac{2N}{1-D/(d-D+1)}
   \left(\frac D{d-D+1}\right)^m
\le\frac{2}{1-D/(d-D+1)}
   \left(\frac{2D}{d-D+1}\right)^m .
$$
Use the consecutive-binomial ratio bound for the numerator and $\binom d{D-m}/\binom dD\le (D/(d-D+1))^m$. For a feasible naive subexponential monomial budget, $D=o(d)$ at large $d$; thus this standard matrix is highly rectangular. This **is not a lower bound for XL, Gröbner or inversion**: full monomial rank is not necessary to recover coefficients. Multipliers with degree above the prescribed cutoff may undergo degree cancellation in the Boolean quotient. The next actual experiments demonstrate exactly why this distinction matters.

## 4. Real nonlinear algebraic experiments

The exact computations use Boolean Möbius transforms of raw observation functions on the entire coefficient cube, including inverse-zero totalization. Multiplication in the Boolean quotient is bitwise OR of monomial indices. The Macaulay equations include root-free constraints on the observed poles, and the implementation chooses the first encoded irreducible monic polynomial deterministically. In the following tables full $H$ is observed except for the explicitly truncated last row.

| Relative degree n | m | d | observed poles | Degree-m raw trace rank | Full raw trace rank |
|---:|---:|---:|---:|---:|---:|
|2|6|12|64|32|63|
|3|4|12|16|15|16|
|4|3|12|8|8|8|
|4|4|16|16|16|16|
|3|6|18|64|63|64|
|4|5|20|22 (truncated)|22|22|

For degree-2 and degree-3 the top-degree cancellation is real, rather than a speculative favorable rank estimate. The last row has $N=22>d$ and lies in the finite-size CFDA core ($22\le 2^{\sqrt{20}}$), unlike the full $H$ count $32$. There is no top-degree dependency in that truncated raw family.

Gaussian elimination proceeds in decreasing degree, so degree-one pivots yield independent affine constraints on the actual coefficients.

| n,m,d,N | cutoff D | generated rows | columns | rank | independent affine constraints |
|---|---:|---:|---:|---:|---:|
|2,6,12,64|6|128|2510|127|0|
|2,6,12,64|7|1664|3302|1036|**12**|
|3,4,12,16|4|32|794|32|0|
|3,4,12,16|5|416|1586|352|8|
|3,4,12,16|6|2528|2510|1681|**12**|
|4,3,12,8|3|16|299|16|0|
|4,3,12,8|4|208|794|184|3|
|4,3,12,8|5|1264|1586|994|3|
|4,4,16,16|4|32|2517|32|0|
|4,4,16,16|5|544|6885|479|3|
|3,6,18,64|6|128|31180|128|0|
|4,5,20,22|5|44|21700|44|0|
|4,5,20,22|6|924|60460|814|0|

In the selected quadratic-extension and cubic-extension samples the coefficient vector is uniquely recovered by affine consequences, with rank **far below** the total monomial column count. Exhaustive coefficient checks find respectively 1,1,7,3,1 matching root-free polynomials in the five full-field cases. For the truncated $d=20$ sample there are 2 matching polynomials even requiring no roots anywhere in $H$; through cutoff 6 no affine consequence was recovered. These root-free counts are a relaxation, not the exact valid seed-orbit count in every degree. The chosen polynomials and rank outputs are regenerated by decoding_verify.py, which uses exact arrays and Python integer elimination; no floating linear algebra.

This is actual successful algebraic decoding of some small examples, disproving the naive claim that full-rank monomial linearization is necessary. It is not a survey of all irreducibles, not a Gröbner lower bound, and not a statistical security test. The complete groups of poles for the successes are asymptotically outside CFDA; the finite truncated case is too small to extrapolate. In the real core $n$ must grow at least like $\sqrt d$ when all $H$ is available. These computations identify structured degree falls and a direct quadratic attack, but neither proves CFDA nor produces an infinite core counterexample. Future specific attacks must investigate higher-degree Macaulay consistency, specialized rational/trace decoding, and truncated subfield observations rather than relying on row counts.
