# Final typed wild/tame character-current specification

This locks the mathematical and resource conventions for the completed CFDA campaign. It incorporates the exact Round XXX construction, not a new unproved duality or an automatic extension of binary security.

## 1. Objects and the exact law

Let $K=\mathbb F_q$, $X$ a smooth geometrically connected projective curve, $U\subset X$ an open with nonzero $Q=|U(K)|$, and $T\to U$ a finite étale torsor under a finite constant abelian group $G$. Choose an auxiliary prime $\ell$ invertible in $K$ and enough coefficient roots of unity; fix the consistent complex character/trace convention. The fiber at a rational point gives a well-defined Frobenius element $g_x\in G$. Set
$$
\mu_T=Q^{-1}\sum_{x\in U(K)}\delta_{g_x},\qquad
\mathscr C_T(\chi)=R\Gamma_c(U_{\bar K},\mathcal L_\chi),
\quad\chi\in\widehat G.
$$
Here $\mathcal L_\chi$ is the rank-one local system obtained from the torsor and character, with Frobenius trace $\chi(g_x)$. The Grothendieck trace formula is
$$
\widehat\mu_T(\chi)=
Q^{-1}\operatorname{Tr}_{\rm alt}(F_q\mid\mathscr C_T(\chi)).
$$
The Fourier convention is $\widehat h(\chi)=|G|^{-1}\sum_y h(y)\overline{\chi(y)}$, $\widehat\mu_T(\chi)=\mathbb E_\mu\chi(y)$. The observation function $h:G\to[0,1]$ is the acceptance probability after encoding a data word in standard basis registers, *not* a character unless the experiment evaluates a parity. The exact current pairing is
$$
\langle\mu_T-U_G,h\rangle=
Q^{-1}\sum_{\chi\ne1}\widehat h(\chi)
\operatorname{Tr}_{\rm alt}(F_q\mid\mathscr C_T(\chi)).
$$
An observer norm is imposed by taking the supremum of the absolute pairing over a specified gate/resource class. It is not a new cohomology theory. On a curve and a geometrically nontrivial rank-one sheaf, only $H_c^1$ contributes (with sign minus). On higher-dimensional or geometrically trivial strata use the full alternating trace.

For the marked projective-line source, work over the actual configuration scheme $B$ of pairwise distinct pole locations, nonzero principal parts and additive constants. The universal punctured line is $\pi:\mathcal U\to B$, with its character sheaves. The relative objects are $\mathscr W_\chi=R\pi_!\mathcal L_\chi$, constructible derived objects with compactly supported base change to fibers. No lissity assertion across changing ramification or collision strata is made. Character multiplication is tensor product at **sheaf** level, not tensor product of compactly supported cohomology complexes.

## 2. Wild Artin–Schreier

For $q=p^d$, distinct marked simple poles $a_i$, and rational functions $f_i$ with exactly those simple poles individually, the equations $z_i^p-z_i=f_i$ give the elementary abelian deck group $\mathbb F_p^N$. Every nonzero linear combination has a nonzero simple pole (no cancellation between distinct poles); an Artin–Schreier coboundary $g^p-g$ has pole orders divisible by $p$. This establishes independence in the geometric function-field quotient and full geometric monodromy. The real output is the trace vector to $\mathbb F_p$.

For a nonzero character $b$, active support size $h$, $f_b=\sum b_i f_i$, and $V$ the complement of its active poles, the cyclic cover is connected. Its ramification is simple-pole wild with different $2(p-1)$, genus $(p-1)(h-1)$. The nontrivial individual character piece of $H_c^1(V,\mathcal L_b)$ has pure dimension $2(h-1)$ by GOS (Swan one at each active pole and no degree-zero/two term), and Frobenius eigenvalues of absolute value $\sqrt q$. The remaining $N-h$ punctures add boundary terms with eigenvalues of absolute value one. Therefore
$$
\dim H_c^1(U,\mathcal L_b)=N+h-2,\qquad
|\widehat\mu(b)|\le \frac{2(h-1)\sqrt q+N-h}{q+1-N}.
$$
For $p=2$ this is the exact core source and estimate. For other fixed $p$ it is an unconditional structural extension, not security inherited from CFDA.

## 3. Tame Kummer

Let $m>1$ divide $q-1$, with a character $\chi:K^\times\to\mu_m$ of exact order $m$. In the standard family take $f_i=x-a_i$ at distinct finite zeros and remove those points and infinity. Kummer classes modulo $m$th powers are independent by each zero valuation, so the deck group is $(\mathbb Z/m)^N$. A character vector $b$ is represented by $\prod f_i^{b_i}$ modulo $m$th powers. Count active points by nonzero valuations modulo $m$. For a support of size $h$ in the standard family the count is
$$
r_b=h+\mathbf1_{\sum b_i\not\equiv0\bmod m}.
$$
Swan conductors are zero; GOS gives pure dimension $r_b-2$ on the complement of active points and $N+1-r_b$ boundary lines upon restriction to the full punctured domain. Hence
$$
|\widehat\mu(b)|\le \frac{(r_b-2)\sqrt q+N+1-r_b}{q-N}.
$$
For other rational functions the actual valuations, including infinity and possible cancellation, must be recomputed. The divisor character law is multiplicative, not the additive-residue law. The complete projective source with one common infinity pole corresponds in its affine patch to a translated multiplicative-symbol PRF, including Legendre for $m=2$. This gives the precise geometric interface, not a proof of PRF security.

## 4. Morphisms, collision and domain changes

For a homomorphism $\alpha:G\to H$, extension of the torsor's structure group reindexes characters by $\eta\mapsto\eta\circ\alpha$ and pushes the empirical law by $\alpha$. The reference uniform law becomes uniform on $\operatorname{im}\alpha$, and therefore remains uniform on $H$ only for a surjection. A geometric coordinate transformation in $\mathrm{PGL}_2(K)$ transports the marked functions, pole sets and domain together; field automorphisms transport coefficient data and preserve trace. Relabeling reindexes factors. Extension of the ground field without changing the configured functions powers Frobenius; changing the configuration simultaneously cannot be replaced by that power operation.

For an open immersion $U\subset U'$ on which the sheaf extends lisse, localization yields the triangle
$$
R\Gamma_c(U,\mathcal L)\to R\Gamma_c(U',\mathcal L)
\to R\Gamma_c(U'\setminus U,\mathcal L)\to .
$$
For geometrically nontrivial characters on curves this gives a short exact boundary-to-$H_c^1$ sequence. The boundary contribution to traces is exact; it is not a canonical relative direct-sum splitting through degenerations. Deletion of coordinates with *fixed* punctures gives exact marginal pushforward. Enlarging from $Q$ good points by $D$ points changes the measure by at most $D/(Q+D)$ in total variation (explicit mixture). This is an essential arithmetic operation.

At wild collision add principal parts per character and reduce modulo $g^p-g$, tracking constants and the actual reduced polar orders; Kummer collision instead multiplies marks and reduces valuations modulo $m$. The local systems and their boundary cohomology may change. For binary different residues at one pole, even full geometric independence of the character classes does not suffice for cryptographic uniformity (XXX's nonlinear repeated-pole countermodel). The type therefore includes the exact pole distinctness and observation model. For simple wild functions, a geometrically trivial character must be evaluated using its remaining constant, whose arithmetic trace may be nonzero.

## 5. Resource and phase convention lock

The binary primitive uses $N$ classical input bits, one measured output, a fixed finite Clifford+$T$ alphabet with one- or two-wire gates, and clean zero ancillas. Clifford operations on arbitrary many wires are not single gates. A used ancillary wire must be incident to a counted gate; unused wires do not change output. Backward propagation proves the $S+1$ light-cone bound. There are no input-correlated auxiliary quantum states, no uncounted measurements or classical postprocessing, no unit-cost RAM/QROM, and no ideal oracle for unlisted pole values. Classical computation, finite-field verification, and lookup overhead must be compiled and counted. Nonuniform selection of parameters and wiring is part of the worst-configuration law, not a free unbounded advice computation. For fixed $p$ or $m$, a nonbinary symbol is encoded in basis bits and reversible fixed-alphabet arithmetic has explicit constant per gate overhead; different encoded observation conventions require a new statement.

The core CFDA and its original exponent point are unaltered. All known unconditional scales and exact failure interfaces are in phase-diagram.md. The optional quantitative question CFDA-Q is separate. Neither an odd-characteristic generalization, nor a Kummer/general nonabelian security law, nor any gate-budget extension is included or proved by default.

Classical foundations are cited in Round XXX functor.md; the final specification only organizes and locks them. The original unconditional refinements in this campaign are the exact collapse families and classification, actual signed super-Weil mass, repeated-pole barrier, nonlinear calibration, dihedral obstruction, moment error floors, and explicit geometric information-loss example. No published cohomology theorem is renamed as a newly created theory.
