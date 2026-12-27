# Hodge-lattice theta filters: exact threshold and maximal false rank

**Original supporting derivation, 27 December 2026. Not a new flagship conjecture.**
The object explicitly retains the integral lattice and the Hodge decomposition, rather than only Laplace spectra. Its quantitative behavior exposes a second obstruction after Round XVII's spectral blindness. Even non-CM projective surfaces on which the rational Hodge conjecture is a theorem can have maximally misleading polynomial-resolution Hodge rank. The result is an elementary lattice theorem with a geometric realization, not a claim to solve the Hodge conjecture.

## 1. Two-scale positive invariant

Let \(V\) be a Euclidean space of dimension \(N\), \(\Lambda\subset V\) a full lattice, \(W\subset V\) a real subspace of dimension \(w\), \(P\) the orthogonal projection onto \(W^\perp\), and \(\Lambda_0=\Lambda\cap W\) of rank \(h\). Write \(d(v)=\|Pv\|\). For \(R\ge1,\ a\ge0\) put
\[
 Z_a(R)=\sum_{v\in\Lambda}\exp[-\pi(\|v\|^2/R^2+R^{2a}d(v)^2)],\qquad
 Z_0^{\rm exact}(R)=\sum_{v\in\Lambda_0} e^{-\pi\|v\|^2/R^2}.
\]
This is invariant under isometries of the triple \((\Lambda,V,W)\). It is not an invariant of the unmarked continuous spectrum. On a smooth projective \(X\) use the torsion-free integral cohomology inside real \(H^{2p}\), Hodge inner product for a specified polarization, and \(W=H^{p,p}\cap H^{2p}(X,\mathbb R)\). The intrinsic exponent below is unchanged under equivalent norms or integral changes of basis. The full theta function depends on the chosen inner product.

Define
\[
 \mu=\inf\{b\ge0:\exists c>0\ \forall v\in\Lambda\setminus W,\
         d(v)\ge c(1+\|v\|)^{-b}\},
\]
where the infimum of the empty set is infinity. If \(\Lambda\subset W\), set \(\mu=0\). The use of actual integral points is essential. Let \(c_0\) be the covolume of \(\Lambda_0\) in its own real span, with \(c_0=1\) for rank zero.

**Theorem 1 (exact threshold away from the endpoint).**
1. \(Z_0^{\rm exact}(R)\sim R^h/c_0\). For all \(a\ge0\), \(Z_a(R)=O(R^w)\).
2. If \(a>\mu\), then \(Z_a(R)-Z_0^{\rm exact}(R)=O_M(R^{-M})\) for every fixed \(M>0\).
3. If \(0\le a<\mu\), then \(\limsup_{R\to\infty}\log Z_a(R)/\log R>h\). More precisely, for every \(a<b<\mu\), \(1<\gamma<(b+1)/(a+1)\), the limsup is at least \(h+1-1/\gamma\).
4. Thus the infimum of the positive polynomial filter exponents which recover rank in the sense \(\lim_{R\to\infty}\log Z_a(R)/\log R=h\) equals \(\mu\), including the infinite case. At the endpoint no assertion is made. If \(W\) is rational, the nonzero projected lattice is discrete and \(\mu=0\).

*Proof.* The first exact asymptotic is ordinary Poisson summation on the rank-\(h\) lattice (or a Gaussian Riemann sum). For the upper bound drop \(R^{2a}\) to 1. Integrate over disjoint fixed-radius balls about lattice points. For \(\|x-v\|\le r\), the inequalities \(\|x\|^2\le2\|v\|^2+2r^2\) and \(\|Px\|^2\le2\|Pv\|^2+2r^2\) bound each term by a constant times the integral on its ball of \(e^{-\pi(\|x\|^2/R^2+\|Px\|^2)/2}\). The integral over \(V=W\oplus W^\perp\) is \(O(R^w)\).

For 2 choose \(\mu<b<a\), then choose \(\epsilon>0\) with \(b(1+\epsilon)<a\). In the ball \(\|v\|\le R^{1+\epsilon}\) every term outside \(W\) carries a factor at most \(\exp[-c'R^{2(a-b(1+\epsilon))}]\); there are \(O(R^{N(1+\epsilon)})\) terms. Outside the ball, the first Gaussian alone bounds the total by \(O(R^N e^{-c''R^{2\epsilon}})\) via lattice annulus counts. These errors are faster than every power.

For 3, by the definition of \(\mu\) there are infinitely many \(v_i\notin W\), of unbounded lengths \(Q_i\), satisfying \(d(v_i)<Q_i^{-b}\) (if only finitely many existed, a smaller constant would give the asserted uniform bound). Set \(R_i=Q_i^\gamma\). The points
\[
 u+m v_i,\quad u\in\Lambda_0,\ \|u\|\le R_i/2,\quad
 |m|\le R_i/(2Q_i)
\]
are pairwise distinct: equality with distinct integers \(m\) would put \(v_i\) in \(W\). They have length at most \(R_i\), and
\(R_i^a d(u+mv_i)\le R_i^{a+1}Q_i^{-b-1}/2\to0\).
Consequently each contributes at least a fixed positive constant, and there are \(\gg R_i^h R_i/Q_i\) points. This proves the lower bound and 4. For a rational \(W\), extend a basis of its rational subspace to a rational basis of \(V\); the quotient map sends \(\Lambda\) to a lattice up to a fixed invertible linear transformation. ∎

In particular a finite \(\mu\) is equivalent to the existence of polynomial-resolution rank recovery. It does NOT guarantee an effective or known bound for the necessary constants; finite samples or a numerical fit of the rank do not certify equality.

## 2. Exact algebraic-coordinate calibration

**Theorem 2.** Suppose \(W\) is the kernel of a matrix with entries in a fixed real number field \(K\) of degree \(D\), in a lattice basis. Then \(\mu\le D-1\). This refers to the coefficients of the period-linear equations, not to a variety merely being defined over a number field.

*Proof.* Multiply the matrix by a fixed integer to make entries algebraic integers. For each lattice vector outside \(W\), choose one nonzero row value \(\xi\). Its absolute field norm is a nonzero integer; each of the other \(D-1\) embeddings is bounded in modulus by \(C(1+\|v\|)\), with uniform \(C\) over finitely many rows. Therefore \(|\xi|\ge C^{-(D-1)}(1+\|v\|)^{-(D-1)}\). The row annihilates \(W\), so \(|\xi|\le C'\|Pv\|\). ∎

For explicit non-CM projective calibrations let
\(X_{t,s}=E_{it}\times E_{is}\) with \(t,s>0\), coordinates \((x_1,y_1,x_2,y_2)\) modulo integers, and the product flat metric
\(dx_1^2+t^2dy_1^2+dx_2^2+s^2dy_2^2\).
Use the orientation \(dx_1dy_1dx_2dy_2\). The two factor classes \(e=dx_1\wedge dy_1,\ f=dx_2\wedge dy_2\) are integral Hodge classes. The integral mixed part is
\[
 v=A\,dx_1dx_2+B\,dx_1dy_2+C\,dy_1dx_2+D'\,dy_1dy_2
\]
(wedges understood). The exact equations for type (1,1) are
\[
 D'=ts\, A,\qquad B=-(s/t) C.
\]
Indeed wedge with \(dz_1\wedge dz_2\), where \(dz_j=dx_j+i t_j dy_j\), yields the scalar \(ts A-D'+i(tB+sC)\), and reality also annihilates the conjugate. The six integral basis forms are pairwise orthogonal; their squared harmonic \(L^2\) norms are
\[
 \|e\|^2=s/t,\quad \|f\|^2=t/s,\quad
 (\|A\|^2,\|B\|^2,\|C\|^2,\|D'\|^2)
 =(ts,t/s,s/t,1/(ts)).
\]
Here the last display abbreviates basis vector norms. All statements are for the harmonic representatives on these flat products.

* Model I: \(t=s=2^{1/4}\). The second equation permits \(B=-C\); the first forces \(A=D'=0\). Rank \(h=3\), covolume \(\sqrt{2}\) (basis \(e,f,dx_1dy_2-dy_1dx_2\)). Both elliptic curves are non-CM since \(it\) is not imaginary quadratic. The field of the equations is \(\mathbb Q(\sqrt2)\). For every \(a>1\), \(Z_a(R)\sim R^3/\sqrt2\).
* Model II: \(t=2^{1/4},s=3^{1/4}\). Both \(ts=6^{1/4}\), \(s/t=(3/2)^{1/4}\) are irrational; hence \(h=2\), covolume 1. They lie in the common field \(\mathbb Q(2^{1/4},3^{1/4})\) of degree at most 16; more sharply, use individual row norms in their respective degree-4 fields to get \(\mu\le3\) directly. Thus \(a>3\) gives \(Z_a(R)\sim R^2\). The elliptic factors are non-CM. In both cases Lefschetz (1,1) identifies rank with Picard rank.

The same diagnostic applies to Round XVII's equal-metric abelian surfaces: their integral Hodge lattices have ranks 3 and 2 and their defining linear coefficients are algebraic, so an adequate \(a\) separates them although every degree spectrum agrees. No claim of distinction by Hodge numbers alone is made.

## 3. Maximal false rank on non-CM projective surfaces

**Theorem 3.** There is a single projective abelian surface \(X\), product of two non-CM elliptic curves, with \(\rho(X)=2\) but for **every** fixed real \(a\ge0\)
\[
 \limsup_{R\to\infty}\frac{\log Z_a(R)}{\log R}=4=h^{1,1}(X).
\]
In particular no finite polynomial resolution exponent can recover the rational Hodge rank on the class of all complex projective varieties, even on a fixed surface.

*Construction and proof.* Take a rapidly lacunary sequence \(N_j\) of integers with \(N_1\ge2,\ N_{j+1}/N_j\to\infty\), e.g. \(N_j=2^{2^j}\). Put
\[
 \lambda=1+\sum_j10^{-N_j},\qquad
 \kappa=2+\sum_j \eta_j10^{-N_j},\qquad \eta_j\in\{1,2\}.
\]
There are uncountably many distinct \(\kappa\); choose one transcendental over \(\mathbb Q(\lambda)\) (all omitted elements are countable). \(\lambda\) is Liouville: the \(j\)-th partial sum with denominator \(q_j=10^{N_j}\) has error \(O(q_j^{-N_{j+1}/N_j})\); the same holds for \(\kappa\). Define
\(t=\sqrt{\kappa/\lambda},\ s=\sqrt{\kappa\lambda}\).
Then \(s/t=\lambda,\ ts=\kappa\). Both \(t^2,s^2\) are transcendental, hence each elliptic factor is non-CM. Both mixed Hodge equations have irrational slopes; the precise rational kernel is the span of \(e,f\), so \(\rho=2\).

Write the truncations as \(p_j/q_j\) and \(r_j/q_j\), respectively. Introduce two independent integral mixed vectors
\[
 v_j=q_j dx_1dx_2+r_j dy_1dy_2,\qquad
 w_j=-p_j dx_1dy_2+q_j dy_1dx_2.
\]
The two mixed equations give residuals \(O(q_j^{1-L_j})\) with \(L_j=N_{j+1}/N_j\to\infty\). In a fixed finite-dimensional Euclidean space, the distance to the kernel is bounded by a constant times the norm of the row-value vector (the nonzero singular values of the two-row map are fixed). Thus \(d(v_j),d(w_j)=O(q_j^{1-L_j})\), whereas each vector has norm \(O(q_j)\).

Let \(B_j=\sqrt{L_j}\) and \(R_j=q_j^{B_j}\). For each fixed \(a\), take all vectors \(n_1e+n_2f+m_1v_j+m_2w_j\) with \(|n_i|\le cR_j,\ |m_i|\le cR_j/q_j\) for a sufficiently small fixed \(c>0\). They are distinct because the supports of the four vectors are disjoint in the integral basis; all have norm at most \(R_j\). Their scaled defect is bounded by \(C R_j^{a+1}q_j^{-L_j}=Cq_j^{B_j(a+1)-L_j}\to0\). At least \(c' R_j^4/q_j^2=R_j^{4-o(1)}\) summands thus contribute a fixed positive amount. Theorem 1 gives the matching \(O(R_j^4)\) upper bound since \(w=4\). ∎

The same fixed surface defeats all fixed exponents; the apparent rank along a subsequence is the entire real Hodge rank, not merely one spurious direction. Nothing in the proof contradicts Hodge algebraicity; in degree two that is already known. This is not a construction over a number field. Complex projectivity imposes no relevant global Diophantine lower bound.

## 4. Picard-rank-one maximal failure, even with a principal polarization

The preceding product examples have Picard rank two. We now obtain the more severe rank-one failure requested by the early-kill gate, on a single *principally polarized* surface, and a sharpened same-metric obstruction.

**Theorem 4.** There are two complex structures \(J_1,J_2\) on the same marked real four-torus with the same flat metric, both principally polarized, with Picard ranks 2 and 1 respectively and identical all-bidegree Dolbeault spectra even after every flat unitary-character twist. The rank-one surface can moreover be chosen so that for all fixed \(a\ge0\), the theta limsup of Theorem 3 is 4.

*Geometry.* Let \(r>0\) be transcendental, \(g=dx_1^2+dx_2^2+dx_3^2+r^2 dx_4^2\), with positive orientation \(dx_{1234}\). Write \(e_i=dx_i\) for \(i\le3\), \(e_4=r dx_4\). A selfdual basis is \(e_{12}+e_{34},e_{13}-e_{24},e_{14}+e_{23}\). For a rational 2-form \(\sum a_{ij}dx_{ij}\) its selfdual projection coordinates, omitting a common \(1/2\), are
\[
 (a_{12}+a_{34}/r,\ a_{13}-a_{24}/r,\ a_{23}+a_{14}/r).
\]
This projection is injective on the rational lattice since \(r\) is irrational. Each unit selfdual direction determines an oriented orthogonal complex structure on the Euclidean four-space (normalize the selfdual form to have norm \(\sqrt2\); as a skew operator it squares to \(-I\)). It descends as a constant complex structure on the torus. Its real (1,1)-space is \(\Lambda^-\oplus\mathbb R\omega_J\). Choose directions from \(\alpha_1^+\), \(\alpha_2^+\), where
\(\alpha_1=dx_{12}+dx_{34}\), \(\alpha_2=dx_{12}+dx_{34}+dx_{13}\).
Here \(\alpha_i\) are integral (1,1) classes with square \(2dx_{1234}\) and positive pairing with \(\omega_J\). Their Hermitian eigenvalues therefore have positive product and positive sum, so \(\alpha_i\) are positive definite. Appell--Humbert yields projectivity. Since \(\int\alpha_i^2/2!=1\), the alternating forms have Pfaffian 1 and unimodular determinant, giving principal polarizations (not necessarily the polarization metric \(g\)).

For \(J_1\), projection into the line \((1+1/r,0,0)\) forces \(a_{13}=a_{24}=a_{23}=a_{14}=0\). The two remaining coordinates are free over \(\mathbb Q\), giving rank 2. For \(J_2\), write \(\lambda=1/r\). The defining equations are
\[
 a_{23}+\lambda a_{14}=0,\quad
 (a_{12}-a_{13})+\lambda(a_{34}-a_{13}+a_{24})+\lambda^2a_{24}=0.
\]
Transcendence forces \(a_{23}=a_{14}=a_{24}=0\), \(a_{12}=a_{34}=a_{13}\); the Hodge lattice is generated by \(\alpha_2\). Lefschetz (1,1) gives Picard rank 1. On a flat Kähler torus the connection Laplacian on a unitary-character twisted form is the scalar connection Laplacian on each coefficient of a parallel frame. The Dolbeault Laplacian equals half this operator. For every character of \(\mathbb Z^4\), each bidegree has multiplicity factor \(\binom2p\binom2q\), independent of \(J\). Thus the entire family of twisted spectra agrees. This strengthens the earlier unlabelled spectral obstruction, even at Picard rank one.

*Rank-one false-rank construction.* Fix \(\lambda\) to be the specific positive Liouville number of Section 3 and \(r=1/\lambda\). For its approximants \(p_j/q_j\) with error \(O(q_j^{-L_j})\), define three integral forms
\[
 v_{1j}=-p_j dx_{23}+q_j dx_{14},\qquad
 v_{2j}=-p_j dx_{12}+q_j dx_{34},\qquad
 v_{3j}=-p_j(q_j+p_j) dx_{12}+q_j^2 dx_{24}.
\]
At \(\lambda=p_j/q_j\) they are in the kernel of the two equations above, by direct substitution. At the fixed transcendental \(\lambda\), the row values of each are \(O(q_j^{2-L_j})\) by the mean value theorem, and the distance to the true real kernel is bounded by this quantity times a fixed constant. The norms of the first two are \(O(q_j)\), of the third \(O(q_j^2)\). The vectors \(\alpha_2,v_{1j},v_{2j},v_{3j}\) are \(\mathbb R\)-linearly independent: use coordinates \(a_{13},a_{14},a_{34},a_{24}\) successively after removing \(\alpha_2\). At \(R_j=q_j^{\sqrt{L_j}}\), take integer combinations with respective coefficients of magnitude at most \(cR_j,cR_j/q_j,cR_j/q_j,cR_j/q_j^2\). Every such vector has length at most \(R_j\) and total scaled defect \(O(R_j^{a+1}q_j^{1-L_j})\to0\). There are \(\gg R_j^4/q_j^4=R_j^{4-o(1)}\) distinct combinations; the Gaussian upper bound is \(O(R_j^4)\). This proves maximal false rank in the rank-one case. ∎

This example cannot be disposed of by dividing out an abundance of exact divisor classes: only the principal polarization line is rational. It also shows that comparing different Hodge metrics is unnecessary for pure-spectrum blindness, and adding unitary character twists does not fix it.

## 5. Firewall and rejection of a sixth flagship

* Lairez–Sertöz, [A numerical transcendental method in algebraic geometry](https://doi.org/10.1137/18M122861X) (2019), already uses lattice reduction and quantifies the risk of numerical Hodge-lattice identification. Their [Separation of periods of quartic surfaces](https://arxiv.org/abs/2011.12316) (published 2023) gives a computable period separation bound for algebraic quartic surfaces. The present threshold concerns polynomial-scale Gaussian filter rank and exact false-rank models, not a rediscovery of those algorithms or an improved general algebraic period bound.
* Nicolas de Saxcé, [Rational approximations to linear subspaces](https://annals.math.princeton.edu/2026/203-3/p02), Annals 203 (2026), studies Grassmannian Diophantine approximation and diagonal lattice orbits. The exponent here is a simpler vector-to-fixed-subspace exponent with an exact rational-kernel correction; no optimal Grassmannian exponent theorem is claimed new.
* Liu–Shen, [Sections of Hodge bundles II](https://arxiv.org/abs/2602.13951) (2026), treats deformation and variational Hodge criteria; Kahn–Otsubo [Periods and CM motives of abelian type](https://arxiv.org/abs/2611.13723) (2026) concerns Hecke characters and CM period realizations. Neither is used as an unverified inference.
* [Lengths of Hodge characters in Fermat varieties](https://arxiv.org/abs/2609.27301) and [odd-degree Fermat fourfolds to degree 199](https://arxiv.org/abs/2608.18134) are 2026 reports of explicit cycle-algebra problems, not blanket resolutions of rational Hodge. [Engel–de Gaay Fortman–Schreieder, integral Hodge counterexamples for abelian varieties](https://arxiv.org/abs/2507.15704) (2025, revised 2026) further forbid conflating rational and integral cycle realization.

A possible restricted research question is whether \(\mu<\infty\) for all smooth projective varieties defined over \(\overline{\mathbb Q}\), using period equations, with effective dependence on the input. The above algebraic-coordinate theorem does not settle it: algebraic equations defining a variety do not make its periods algebraic. Even an effective positive answer would certify the *Hodge lattice*, not produce algebraic cycles in higher codimension. Equality of the resulting rational rank with the rank of the algebraic cycle image would merely restate rational Hodge, not a new self-contained mechanism. Therefore the fourth gate fails; this direction is retained as supporting theory and a sharply delineated obstruction, not promoted as a new SSS* or SSS+ conjecture. The most relevant further pressure test is a true algebraic-base example with unexpectedly large approximation exponents, or a genuine new mechanism to generate Chow representatives rather than only recover Hodge rank.
