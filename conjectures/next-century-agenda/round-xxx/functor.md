# Typed character–cohomology functor: wild and tame extensions

These are unconditional structural results of Round XXX. They refine the Round XXIX trace-level presentation; they do not prove unrestricted CFDA or automatically extend its conjectured security to other characteristics.

## 1. Typed source and relative functor

Fix $K=\mathbb F_q$, $\ell\ne\operatorname{char}K$ and an $\ell$-adic coefficient field containing the required roots of unity, with a choice of complex character values. A typed source is $(X,U,G,T)$, with $X$ a smooth projective geometrically connected curve, $U\subset X$ nonempty open, $G$ a finite constant abelian group, and $T\to U$ a finite étale $G$-torsor. Geometric connectedness is a property, not an axiom of the category. For every $x\in U(K)$ let $g_x\in G$ be the Frobenius element of its fiber, using consistent Frobenius/character conventions. For each $\chi\in\widehat G$ define the rank-one local system $\mathcal L_\chi$ with stalk trace $\chi(g_x)$ and the Frobenius complex
$$
\mathscr C(U,T)(\chi)=R\Gamma_c(U_{\bar K},\mathcal L_\chi).
$$
The trace formula gives
$$
Q\widehat\mu(\chi)=\sum_{x\in U(K)}\chi(g_x)
=\operatorname{Tr}_{\rm alt}(F_q\mid\mathscr C(U,T)(\chi)),
\quad Q=|U(K)|.
$$
For geometrically nontrivial $\chi$, $H_c^0=H_c^2=0$, so the alternating trace is minus the $H_c^1$ trace. If $h:G\to[0,1]$, use $\widehat h(\chi)=|G|^{-1}\sum_{y\in G} h(y)\overline{\chi(y)}$. The exact signed pairing is
$$
\langle \mu-\mathrm{Unif}(G),h\rangle=
Q^{-1}\sum_{\chi\ne1}\widehat h(\chi)
\operatorname{Tr}_{\rm alt}(F_q\mid\mathscr C(U,T)(\chi)).
$$
The reference uniform law depends on the specified deck group. At the sheaf level $\mathcal L_\chi\otimes\mathcal L_{\chi'}\simeq\mathcal L_{\chi\chi'}$. This does **not** make compactly supported cohomology complexes multiplicative under tensor products.

For a homomorphism $\alpha:G\to H$, extension of structure group $T\mapsto\alpha_*T$ satisfies $\mathcal L_\eta(\alpha_*T)\simeq\mathcal L_{\eta\circ\alpha}(T)$; thus $\mathscr C(U,\alpha_*T)(\eta)\simeq\mathscr C(U,T)(\eta\circ\alpha)$. At measure level $\widehat{\alpha_*\mu}(\eta)=\widehat\mu(\eta\circ\alpha)$. Uniform reference pushes forward to uniform on $\operatorname{im}\alpha$, hence reference law on all $H$ is preserved if and only if $\alpha$ is surjective.

Let $B$ be the configuration scheme parametrizing ordered distinct poles in $\mathrm{Conf}_N(\mathbb P^1)$ with their nonzero simple principal parts and additive constants. On the universal punctured line $\pi:\mathcal U\to B$ the simultaneous Artin–Schreier equations define the finite étale torsor; the relative object is $\mathscr W_\chi=R\pi_!\mathcal L_\chi$. Compactly-supported base change gives the corresponding compactly-supported complex on each geometric fiber. It is constructible; we do not claim lissity across collision strata. PGL2 equivariance transports poles **and functions**, label permutations reindex characters, field conjugacy preserves absolute trace, and fixed-configuration field extension powers Frobenius. These operations are defined before taking $R\pi_!$. Changing the field while changing the configuration is not the fixed-configuration limit.

## 2. Punctures, collision, and functorial corrections

If $U\hookrightarrow U'$ deletes a finite set $D=U'\setminus U$ on which the character sheaf is lisse on $U'$, localization is
$$
R\Gamma_c(U,\mathcal L|_U)\to R\Gamma_c(U',\mathcal L)
\to R\Gamma_c(D,\mathcal L|_D)\to.
$$
For a geometrically nontrivial rank-one sheaf the long exact sequence reduces to
$$
0\to\bigoplus_{x\in D(\bar K)}\mathcal L_x\to
H_c^1(U,\mathcal L|_U)\to H_c^1(U',\mathcal L)\to0.
$$
This is canonical; a direct-sum expression as used to compute Round XXIX traces does not by itself specify a relative direct-sum splitting. Retaining the old puncture set gives exact character reindexing after coordinate deletion. Enlarging the domain adds its boundary measure with mixture coefficient $|D(K)|/(|U(K)|+|D(K)|)$, bounding total variation by that number.

In characteristic $p$, the character with coefficient vector $b$ is determined by $f_b=\sum_i b_i f_i$ modulo $g^p-g$. On collision, add principal parts at a common pole before computing conductor. Pole orders divisible by $p$ may be reduced by subtracting appropriate $g^p-g$, and constants have to be retained over the ground field: an arithmetic coboundary plus constant $c$ produces the constant phase $e^{2\pi i\operatorname{Tr}(c)/p}$. Geometric triviality alone does not determine that phase.

**Non-simple-pole obstruction.** In characteristic two, $f_1=1/(x-a)$ and $f_2=1/(x-a)^2$ have sum $g^2+g$ with $g=1/(x-a)$, hence their two trace bits always coincide. The equality test has gap $1/2$. More generally at arbitrarily many distinct poles take $g_i=1/(x-a_i)$ and $f_i=g_i^p-g_i$. Each has just one pole of order $p$, but all the trace outputs are zero. Thus “one pole of uniformly bounded order” is not a suitable replacement for a simple pole. Distinct simple poles give linearly independent geometric Artin–Schreier classes since any nonzero combination has a simple pole, whereas a pole of $g^p-g$ has order divisible by $p$. This is a sufficient nondegeneracy criterion, not a basis of the entire Artin–Schreier quotient of the rational function field. Configuration-separation.md proves a still sharper nonlinear barrier when several independent residues occur at the same pole.

## 3. Odd-characteristic Artin–Schreier

Let $q=p^d$, $p$ any prime, and set $G(x)_i=\operatorname{Tr}_{K/\mathbb F_p}f_i(x)$ at distinct simple poles. The simultaneous equations $u_i^p-u_i=f_i$ give full geometric deck group $\mathbb F_p^N$: the classes are independent by their unique poles; a proper subgroup would be annihilated by a nonzero character and the corresponding linear combination of roots would descend to the base rational function field, contradicting independence.

For a nonzero coefficient vector $b$, let $h=|\operatorname{supp} b|$ and $V_b$ be the line minus its $h$ active poles. On the cyclic cover $C_b:y^p-y=f_b(x)$ the ramification index at each active pole is $p$. A local parameter at that pole has valuation $p$ on the cover, $v(y)=-1$, and $1/y$ is a uniformizer there. For each nontrivial translation $y\mapsto y+c$, the difference $1/(y+c)-1/y$ has valuation 2. Thus the different exponent is $2(p-1)$ and Riemann–Hurwitz gives $g(C_b)=(p-1)(h-1)$. The Grothendieck–Ogg–Shafarevich Euler characteristic of the nontrivial character sheaf on $V_b$ is $2-h-h=2-2h$ (Swan conductor one at each active simple pole), so
$$
\dim H_c^1(V_{b,\bar K},\mathcal L_b)=2(h-1).
$$
Equivalently this is the nontrivial deck-character summand of $H^1(C_b)$: the boundary at active poles is fixed by the deck group and contributes nothing to this character. All eigenvalues have weight one. Adding the $N-h$ other punctures adds weight-zero lines by localization. Therefore
$$
\dim H_c^1(U,\mathcal L_b)=N+h-2,\qquad
\boxed{|\widehat\mu(b)|\le \frac{2(h-1)\sqrt q+N-h}{q+1-N}}.
$$
The bound is on the **individual character** and has no factor $p-1$ (which occurs in the full cyclic cover's genus). This provides an exact typed $p$-ary variant. Any high-complexity conjectural extension must specify its own observation circuit alphabet and error/resource regime.

**Exact calibration over $\mathbb F_9$.** In $K=\mathbb F_3[t]/(t^2+1)$, use $(f_1,f_2)=(x^{-1},x)$ on $K^\times$. The output trace-pair counts in order $0,1,2$ are
$$
\begin{pmatrix}2&0&0\\0&1&2\\0&2&1\end{pmatrix}.
$$
The $(1,0),(0,1)$-means are $-1/8$, the $(1,1)$-mean is $5/8$, the $(1,-1)$-mean is $1/4$. The genus-two cyclic cover $y^3-y=x+x^{-1}$ has exactly 20 rational points, trace $-10$, with its two nontrivial summands each trace $-5$. These are exact finite checks reproduced by verify.py.

## 4. Tame Kummer character system (including Legendre)

Let $m>1$ divide $q-1$, choose a character $\chi:K^\times\to\mu_m$ of exact order $m$. For distinct finite poles/zeros $a_i$, take $f_i=x-a_i$, $U=\mathbb A^1\setminus\{a_i\}$ (infinity is also excluded). The simultaneous cover $u_i^m=f_i$ has full geometric deck group $(\mathbb Z/m)^N$, since valuations at individual $a_i$ establish independence of Kummer classes modulo $m$. For $b\ne0$, lift coordinates by integers and take the multiplicative character of $\prod_i f_i^{b_i}$. The active ramification count is
$$
r_b=h+\mathbf1_{\sum_i b_i\not\equiv0\pmod m},\quad
h=|\operatorname{supp}b|.
$$
The last term accounts for the valuation at infinity. GOS on the complement of active points yields pure $H_c^1$ dimension $r_b-2$, as Swan conductors are zero (tame). Nontriviality implies $H_c^0=H_c^2=0$. The $N+1-r_b$ other removed points add weight-zero lines. Thus
$$
\boxed{|\widehat\mu(b)|\le
\frac{(r_b-2)\sqrt q+(N+1-r_b)}{q-N}} .
$$
For general rational functions the active valuations are modulo $m$, not the nominal poles or degrees. Kummer fusion multiplies functions and reduces modulo $m$th powers; the character-indexed complex, equivariances, deletion, and reference-law conventions are the same as above. This is the correct classical odd-characteristic Legendre ($m=2$) framework without claiming any new cryptographic security assumption is proved.

**Exact calibration over $\mathbb F_7$.** For $m=3$, $\chi(3)=\zeta_3$, marks $(x,x-1)$ and good domain $\mathbb F_7\setminus\{0,1\}$, the exponent counts are
$$
\begin{pmatrix}0&0&1\\0&1&1\\1&1&0\end{pmatrix}.
$$
The $(1,1)$-character sum is $2+3\zeta_3^2$ of modulus $\sqrt7$, exactly attaining the pure Weil upper bound with active points $0,1,\infty$. The $(1,-1)$-character sum is $-1$, with pure dimension zero and a weight-zero infinity boundary. Thus even a tame extension needs the localization correction in its trace law.

## 5. Square-root-scale collapse in wild and tame coverings

**Wild.** Let $q=r^2$, $r=p^j$, $H=\mathbb F_r\subset K$ and take $N=r$ marks $f_a(x)=1/(x-a)$ for $a\in H$. Logarithmic differentiation gives
$$
\sum_{a\in H}1/(x-a)=-1/(x^r-x).
$$
For $x\notin H$, $z=x^r-x\ne0$ satisfies $z^r=-z$. Inverse $z^{-1}$ also has relative trace zero to $H$, so the sum of the absolute trace coordinates is zero. At infinity every term is zero. The sum-zero test has gap $1-1/p$, and all $p-1$ nontrivial full-sum characters have mean one. The cyclic cover has genus $(p-1)(r-1)$ and exact point count $p(q+1-r)+r$. This is full geometric monodromy despite complete arithmetic collapse for that test.

If a nontrivial character supported on $h$ of $N$ total simple poles is constant on the good domain, then
$$
q+1-N\le2(h-1)\sqrt q+N-h,\quad
h\ge\frac{q+1-2N+2\sqrt q}{2\sqrt q-1}.
$$
For full support on its own puncture set ($N=h$),
$$
h\ge\frac{q+1+2\sqrt q}{2\sqrt q+1}>\sqrt q/2.
$$
For $h=p^i$ over a square $q=p^{2j}$, full-support collapse cannot occur when $i<j$. The subfield construction attains $i=j$: exact threshold within this cardinality class. It is not the unrestricted minimum; finite-field-audit.md actually improves the binary upper bound with nonconstant residues.

**Tame.** Let $q=r^2$ and $m>1$ divide $r+1$. On $\mathbb A^1(K)\setminus H$, take $f_a(x)=x-a$ for every $a\in H$. Then $\prod_{a\in H}(x-a)=x^r-x$. The nonzero relative trace-zero elements form a single coset $z_0H^\times$ of $H^\times$ in $K^\times$. Since $m\mid r+1$, every element of $H^\times$ is an $m$th power in $K^\times$. Thus the full product character is constant, giving a gap $1-1/m$ despite full geometric Kummer monodromy. For quadratic character ($m=2$, odd $r$) the constant is $(-1)^{(r+1)/2}$: use $z^{r-1}=-1$ and exponent $(q-1)/2$. The same square-root-scale arithmetic obstruction is present both in wild Artin–Schreier and tame multiplicative families.

## Foundations and limitations

Classical sources: [Stacks Project, Artin–Schreier sequence](https://stacks.math.columbia.edu/tag/0A3J); [trace formula](https://stacks.math.columbia.edu/tag/03SJ); [Katz, Estimates for Soto-Andrade sums](https://web.math.princeton.edu/~nmk/old/sotosums.pdf); [Grothendieck–Ogg–Shafarevich formula application, p. 51](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p01-p.pdf). The mathematical additions are the precise typed refinement, conductor formulas, exact calibrations, and explicit matched arithmetic barriers. Classical cohomological foundations, character covers and trace estimates are not new here. Odd-characteristic/Kummer circuit security is a separate open extension; the structural identities do not imply it.
