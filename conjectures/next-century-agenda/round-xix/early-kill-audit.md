# Round XIX: independent early-kill audit, no maintenance of older flagships

The one retained proposal is [CM cycle-norm rigidity](cm-cycle-norm-rigidity.md). These tests explain why neither prime-marginal positivity nor proof topology is nominated as a second flagship. All mathematical obstructions below are new work in this round or explicit derivations of familiar facts; no claim of priority for classical ingredients. None of these deductions assumes a 2026 proof claim.

## 1. Hodge–Tate marginal blindness in every positive codimension

**Theorem A.** Take a non-CM elliptic curve \(E/\mathbb Q\) and for each \(m\ge1\) the standard projected symmetric-power block
\[
 W_m=\operatorname{Sym}^{2m}H^1(E,\mathbb Q)(m)
       \ \subset H^{2m}(E^{2m},\mathbb Q)(m).
\]
It has no rational Hodge classes, yet in its realization at every good prime \(p\) there is a nonzero rational \(\ell\)-adic class of an algebraic cycle defined over \(\mathbb F_p\), for each \(\ell\ne p\). At ordinary good primes this spans the unique eigenvalue-one line for Frobenius on \(W_m\).

*Proof.* The non-CM elliptic Hodge group is \(\mathrm{SL}_2\): it is connected reductive and contained in the symplectic group of rank two, and a proper positive-dimensional connected reductive subgroup would be a torus, giving extra rational endomorphisms. Then the positive symmetric power \(\operatorname{Sym}^{2m}\) is nontrivial irreducible, so the rational Hodge invariants vanish. The Tate twist does not change invariants for the Hodge circle.

At good \(p\), write the two Frobenius roots \(\alpha,\beta\) with \(\alpha\beta=p\). The eigenvalues of \(\operatorname{Sym}^{2m}H^1(m)\) are \((\alpha/\beta)^j,\ -m\le j\le m\), counting multiplicity. Thus \(1\) occurs, and exactly once when \(p\) is ordinary because \(\alpha\) and \(\beta\) have distinct \(p\)-adic valuations. To see an actual algebraic representative, take the graph of Frobenius on the reduced elliptic curve and project to the degree-one Künneth factors using the algebraic projector \(\pi_1=\Delta-\{O\}\times E-E\times\{O\}\). Under the polarization \(H^1\otimes H^1(1)\cong\operatorname{End}(H^1)\), the result represents Frobenius or the transpose convention, depending on which side acts. Subtract its trace divided by 2 times the projected diagonal (identity). It is nonzero since \(a_p^2\ne4p\) for prime \(p\) and integer \(a_p\); it lies in the trace-free endomorphisms, identified with \(\operatorname{Sym}^2 H^1(1)\) by the alternating pairing. This is an algebraic cycle over the residue field with rational coefficients. Its \(m\)-fold external product projected by the full symmetric-power projector is the \(m\)-th power of a nonzero binary quadratic polynomial, hence nonzero. The projector is algebraic: average permutations of the \(2m\) factors after the degree-one projections, inserting the sign of the geometric permutation to compensate for Koszul signs on odd cohomology. At all good primes the cycle is Frobenius-invariant because it is defined over the finite field, and the construction is nonzero also in the supersingular case. ∎

This is an all-codimension explicit obstruction to using *marginal* local Tate ranks of a canonical factor or the existence of actual local cycle representatives at every prime to deduce global Hodge classes. It does not refute methods preserving compatible horizontal classes, full Frobenius characters, or the crystalline Hodge filtration. For instance averaging characters of irreducible compact \(\mathrm{SU}_2\) representations would give zero; averaging dimensions of pointwise eigenvalue-one kernels gives positive values. These two averages must not be confused. CCNR approximates a **fixed rational tensor** on a marked torus and thus does not use the false marginal implication. See the classical Hodge group discussion in [Arapura's notes, §8.3](https://www.math.purdue.edu/~arapura/preprints/cmplAG.pdf), and [Deligne, Hodge cycles on abelian varieties](https://jmilne.org/math/Documents/Deligne82.pdf). The p-adic variational Hodge results of [Bloch–Esnault–Kerz](https://arxiv.org/abs/1203.2776) are a separate filtered lifting theory, not used in this elementary obstruction.

## 2. Two analytic automorphic no-go theorems

### Theorem B: finite reciprocal Satake moment inertia

Let a multiset of nonzero Satake parameters for an unramified unitary GL_n local representation be \(\{\alpha_1,\ldots,\alpha_d\}\) with distinct values of multiplicities \(m_i>0\). It is invariant with multiplicity under \(\alpha\mapsto1/\bar\alpha\) (unitarity identifies contragredient and conjugate). Write \(\sigma\) for this involution on the indices, \(s_k=\sum_i m_i\alpha_i^k\) for all signed integers k. Form the Hermitian Toeplitz moment matrix \(T=(s_{a-b})_{0\le a,b<d}\). Then its inertia is:
* one strictly positive eigenvalue per unit-circle distinct parameter;
* one positive and one negative eigenvalue per distinct reciprocal-conjugate off-circle pair.

In particular the finite \(d\times d\) test \(T\succeq0\) is already exactly temperedness, rather than an independent global positivity principle.

*Proof.* In the Vandermonde matrix \(V_{ai}=\alpha_i^a\), \(D=\operatorname{diag}(m_i)\), \(P\) is the permutation matrix of \(\sigma\). Since \(\bar\alpha_{\sigma(i)}=\alpha_i^{-1}\) and \(m_{\sigma(i)}=m_i\), we have \(T=VDPV^*\). The invertible Vandermonde gives congruence preserving inertia. Decompose \(DP\) into blocks \(m_i\) of size one or \(\left(\begin{smallmatrix}0&m_i\\m_i&0\end{smallmatrix}\right)\) of size two. This proves the statement. For the \(n\times n\) matrix use the full-column-rank rectangular Vandermonde and add \(n-d\) zero eigenvalues. ∎

For a concrete hiding obstruction take \(n=2m\), \(r=p^\vartheta>1,\ 0<\vartheta<1/2\), and \(\alpha_j=r\zeta_m^j,\beta_j=r^{-1}\zeta_m^j\) for \(0\le j<m\). These reciprocal-conjugate pairs are compatible with unitary complementary-series local data of GL₂ factors (or take them simply as formal Satake multisets with the required symmetries). The product is 1 and \(s_k=0\) for \(0<|k|<m\), so the first \(m\times m\) Toeplitz matrix is exactly \(2m I\) despite every parameter being off-circle. At \(k=m\), \(s_m=m(r^m+r^{-m})>2m\), and the principal minor on indices \(0,m\) is negative. Low finite moments of growing-rank families cannot silently be promoted to full positivity. Classical positive-definite-function/Herglotz tests are not new Ramanujan principles; this exact finite inertia supplies the explicit equivalence.

### Theorem C: finite Euler-modification rigidity

A limiting empirical distribution of bounded tests at unramified primes cannot see finitely many local modifications, nor can a normalized sum whose normalizing denominator grows to infinity if the changed terms are fixed. In particular a formal replacement of one pair of Satake parameters by \((p^\vartheta,p^{-\vartheta})\), \(0<\vartheta<1/2\), preserves all such limiting distributions and keeps the local logarithmic Rankin–Selberg coefficients nonnegative (they are \(|s_k|^2/k\)). The new local finite-factor zeros or poles are strictly to the left of \(\operatorname{Re}s=1/2\). This is not claimed to be a global automorphic function.

The full functional equation is a precise obstruction to such a formal construction. Suppose two meromorphic completed functions satisfying unitary functional equations at \(s\leftrightarrow1-\bar s\) have the same archimedean gamma factors, possibly different positive conductors, and Euler factors agreeing at all but finitely many primes. Suppose every factor of each changed inverse Euler polynomial has the form \(1-\alpha p^{-s}\) with \(|\alpha|<p^{1/2}\). Then the changed factors necessarily agree too.

*Proof.* On the absolutely convergent half-plane their uncompleted ratio \(R(s)\) is the finite product of local rational factors in \(p^{-s}\), hence by continuation this meromorphic expression is the ratio everywhere. Write the completed functions as \(Q_j^{s/2}G(s)L_j(s)\), with unitary equations. Dividing gives
\[
 R(s)=\epsilon (Q_1/Q_2)^{1/2-s}\,
                         \overline{R(1-\bar s)},\quad |\epsilon|=1.
\]
The finite local factor ratio has divisor contained in \(\operatorname{Re}s<1/2\), whereas the equation reflects its divisor across the line. Therefore it has no divisor. For one prime any uncanceled rational root produces an entire vertical arithmetic progression of zeros or poles of period \(2\pi/\log p\). Progressions from distinct primes intersect in at most one point, since equality of two different points would imply a nontrivial rational relation between \(\log p\) and \(\log q\), impossible by unique factorization. There are only finitely many other root progressions. Hence an uncanceled same-prime root cannot be canceled by other primes. All same-prime rational factors must have no finite nonzero root/pole; their value at \(p^{-s}=0\) is one so they are constant one. ∎

This theorem does not imply that equal limiting statistics force finite local disagreement, or that a weak density-one result forces all-place Ramanujan. It shows why full analytic compatibility is essential, while empirical marginal positivity alone is blind.

### Literature firewall and decision

Generalized Li coefficient positivity was already formulated by [Lagarias, 2007](https://www.numdam.org/articles/10.5802/aif.2311/); the [2026 automorphic RH second-moment criteria](https://arxiv.org/abs/2605.24363) and [2026 quasi-RH criteria for automorphic L-functions](https://nextrxiv.org/papers/NR-2026.1751) already study analytic moment/Rankin–Selberg routes. For the cusp-form family, [Choi–Lee–Lee–Lim 2025](https://doi.org/10.1002/mana.70033) proves a weighted vertical equidistribution and density-one Ramanujan statement at a fixed prime; it is not the full pointwise conjecture. [Effective QUE, December 2026](https://arxiv.org/abs/2612.24668) and [Low moments of Hecke eigenvalue sums](https://arxiv.org/abs/2609.15937) are relevant current reports, not used as proof inputs. Sharpening a moment test to exponentially amplify individual exceptional eigenvalues may recover RP but is just the standard high-moment strategy plus pointwise positivity unless an independent universality law is proved. We do not nominate that as a flagship.

The [December 19 2026 reported BSD rank equality](https://github.com/openai/math/tree/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026), [elliptic and symmetric-power RH report](https://github.com/openai/math/tree/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026), and [October Goldfeld report](https://github.com/openai/math/tree/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026) materially change the literature boundary. We verified the statements, not the entire manuscripts. A prospective new direction yielding only one of these reported conclusions is not presented as untouched. No general nonabelian RH or Langlands functoriality conclusion is obtained here.

## 3. Proof topology can be exponentially large even for locally minimal easy contradictions

**Theorem D.** For every \(n\ge2\), there is a minimally unsatisfiable width-three CNF of linear size, each variable in at most four clauses, primal treewidth at most four, with resolution and circuit IPS refutations of linear size and a nerve of clause-falsifying subcubes with reduced Betti rank at least \(2^n\) in degree \(n-1\).

For \(i=1,\ldots,n\), introduce guarded clauses
\[
 \neg z_i\lor x_i,\quad
 \neg z_i\lor\neg x_i\lor y_i,\quad
 \neg z_i\lor\neg x_i\lor\neg y_i .
\]
Add ladder clauses \(A_1=z_1\lor w_1,\ A_i=\neg w_{i-1}\lor z_i\lor w_i\) for \(2\le i<n\) and \(A_n=\neg w_{n-1}\lor z_n\). Resolve the latter two guarded clauses to \(\neg z_i\lor\neg x_i\), then with the first to \(\neg z_i\). Propagate ladder resolution to contradiction in \(O(n)\) steps, even with uniformly bounded derived width. Every clause is essential. Remove \(A_i\): put all \(z_j=0\), set \(w_j=1\) for \(j<i\) and 0 for \(j\ge i\). Remove one guarded clause in block \(i\): set only \(z_i=1\), choose \(x_i,y_i\) to satisfy the two remaining clauses (possible by inspecting the three distinct falsifying patterns), and choose the same ladder switch. These are satisfying witnesses. The path bags \(\{w_{i-1},w_i,z_i,x_i,y_i\}\) ignoring nonexistent boundary variables give treewidth at most four. Occurrence counts are immediate.

If the nerve vertices are clauses and faces are jointly falsifiable clause subsets, each guard block contributes three pairwise disjoint falsifying subcubes, respectively \(z_i=1\) with \(x_i=0\), \(x_i=1,y_i=0\), \(x_i=1,y_i=1\). Across blocks there are no shared variables, hence all choices compatible. The induced guard-block nerve \(K=D_3^{*n}\) is the join of \(n\) discrete three-point spaces. Its reduced homology in degree \(n-1\) has rank \(2^n\): use the tensor product of augmented simplicial chain complexes under join, or induct from the rank-two reduced degree-zero homology of a three-point set and the join homology formula over \(\mathbb Q\).

The full nerve retracts simplicially onto \(K\). Map ladder vertex \(A_i\) to one fixed guard vertex of block \(i\), and fix all guard vertices. Every falsifying assignment of \(A_i\) has \(z_i=0\), hence a simplex containing it cannot contain any guard vertex of block \(i\); distinct ladder vertices map into different blocks. Images of all simplices therefore contain at most one vertex of each block, exactly the faces of \(K\). A retraction induces an injection on reduced homology, proving the desired exponential rank even after imposing local structure and minimal unsatisfiability.

For algebraic IPS over any field, the guard falsification polynomials
\[
 G_{i1}=z_i(1-x_i),\quad G_{i2}=z_ix_i(1-y_i),\quad G_{i3}=z_ix_iy_i
\]
sum identically to \(z_i\). Put \(w_0=1,w_n=0\); ladder falsification polynomials are \(B_i=w_{i-1}(1-z_i)(1-w_i)\). Use the exact polynomial telescoping identity
\[
 1=\sum_{i=1}^n\left[
 \left(\prod_{j<i-1}w_j\right) B_i+
 \left(\prod_{j<i} w_j\right)(1-w_i)\sum_{r=1}^3 G_{ir}\right].
\]
For each \(i\), the term equals \((\prod_{j<i}w_j)(1-w_i)\); summing telescopes. Products over nonexistent indices are one. Replace each constraint polynomial in the displayed linear combination by its own placeholder variable. This gives an ideal proof system certificate \(C(x,Y)\) with \(C(x,0)=0, C(x,F(x))=1\), needing no Boolean axioms. Prefix products computed once give \(O(n)\) arithmetic gates. Even if expanded without reuse the certificate has quadratic-size unbounded-fan-in constant-depth formula (products of literals and one placeholder, sum). The resolution proof also gives a polynomial-size Frege and Extended Frege proof by elementary clause inference simulation. ∎

Thus enormous nerve Betti rank fails as a universal lower bound on resolution, IPS, or EF complexity even for essential bounded-width bounded-occurrence local formulas. There is no redundant contradictory spectator and no reliance on the polynomially unbounded open EF-vs-IPS simulation. This is stronger than merely noting that arbitrary equivalent tautologies have different topology. It also defeats the simplest attempted local/nerve-topological refinement after Round XVIII's algebraic hypersurface Betti failure. It does not exclude cancellation-sensitive proof-geometric invariants.

Relevant primary research: [Grochow–Pitassi, IPS and circuit complexity](https://arxiv.org/abs/1404.3820), [2025 IPS fragment lower bounds](https://arxiv.org/abs/2507.09515), [2026 Frege simulation beyond noncommutativity](https://eccc.weizmann.ac.il/report/2026/166/), [2026 proof analysis for bounded-depth Frege](https://arxiv.org/abs/2611.08305), and the [reported November 2026 Valiant hierarchy separations](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026). A superpolynomial lower bound for EF alone is not a proof that NP differs from coNP (p-optimal proof systems are a separate issue). We found no new independent positive complexity conjecture with the requisite rigorous major reduction, and do not nominate one.

## 4. Admission decision

* Channel A: retain **one** new provisional lower-confidence SSS*-track proposal, CCNR. The *sharp norm law*, not bare CM-cycle existence or the familiar compactness argument, is the new candidate. Direct conditional transfer to all abelian Hodge is proved; nondegenerate higher-codimension uniform linear tests and a sharp primitive obstruction are given. Qualitative precedents and current CM Hodge reports are explicitly credited; no exotic CM case is claimed solved by the candidate.
* Channel B: only the above obstruction and equivalence theorems. No nomination.
* Channel C: only the essential-clause proof-geometry countertheorem. No nomination.

No old conjecture has been modified or maintained. The sixth candidate is a genuine **conditional research hypothesis**, not a solved problem or external SSS judgment. Its present most dangerous unresolved issue is linear fixed-multiplier lifting for genuinely exceptional CM Hodge tensors.
