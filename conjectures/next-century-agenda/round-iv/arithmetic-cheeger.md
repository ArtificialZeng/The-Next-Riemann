# Original — Two-Sided Arithmetic Cheeger Principle (TACP)

**Date: 26 December 2026 UTC. Origin: Original proposed bridge between arithmetic support stability and analysis. Screening: S* candidate, SSS-track.** The underlying higher-dimensional expansion and local spectral approximation subjects are classical. The proposed content here is the two-sided, coefficient-uniform sparse-matrix assertion, with precise proofs of a failure mechanism and restricted cases. General theorem unknown; priority unverified.

## 1. Statement

Fix integers D,B≥1 and a constant η>0. A finite rectangular matrix A with integer entries is called (D,B)-sparse if each row and each column has at most D nonzero entries, each of absolute value at most B. Let |u|_0 denote the number of nonzero coordinates, over a field F. Define its Hamming filling expansion by

$$
h_F(A)=\inf_{0\ne y\in\operatorname{im}_F A}
\frac{|y|_0}{\min\{|x|_0:Ax=y\}} ,
$$

with infimum +∞ if A is zero over F. Equivalently it is the syndrome support size divided by distance in Hamming norm to the kernel. Use unnormalized support counts; the statement does not assume the matrix is square or full rank.

**Conjecture (two-sided arithmetic Cheeger principle).** There exists γ=γ(D,B,η)>0 such that for every nonzero (D,B)-sparse integer matrix A satisfying

$$
h_{\mathbb Q}(A)\ge\eta,\qquad h_{\mathbb Q}(A^T)\ge\eta ,
$$

the smallest positive real singular value obeys

$$
\boxed{\sigma_{\min}^{+}(A_\mathbb R)\ge\gamma.}
$$

By Section 2, the hypotheses are equivalent to demanding the same inequalities over all sufficiently large prime fields (the threshold may depend on the particular finite matrix). Requiring them over every prime field is a sufficient but possibly strictly stronger version. There is no assumption on the dimensions of the kernel or cokernel.

For boundary matrices in finite chain complexes, these constants measure exact sparse filling on both sides modulo kernels. The proposed law would supply an analytic spectral gap from purely combinatorial arithmetic data, without presupposing that links are spectral expanders. It would also yield effective local approximation of certain determinant densities once a modulus γ is given. It is **not** the standard higher-dimensional Cheeger inequality, whose naive versions are false, and does not assert that arbitrary mod-2 cosystolic expanders alone have a real spectral gap.

## 2. The exact arithmetic common-support lemma (unconditional)

Let A have m rows and n columns. For S⊂[m] write W_S=im A∩F^S, where F^S is the coordinate subspace of vectors supported on S. Let A_J denote the columns with indices J. Over an infinite field,

$$
h_F(A)\ge\eta
\quad\Longleftrightarrow\quad
\forall S\ \exists J,\quad |J|\le\lfloor|S|/\eta\rfloor,\quad W_S\subseteq\operatorname{im}A_J .
$$

**Proof.** The expansion condition says each y∈W_S lies in some im A_J with the stated cardinality bound. If every such intersection im A_J∩W_S were proper in W_S, their finite union could not cover W_S over an infinite field. Thus a single J works for the entire subspace. Conversely take S=supp(y). This yields a common linear lifting supported on J for W_S by choosing preimages of any basis. The zero-dimensional case holds with J empty.

The same argument works over F_p when p exceeds the total number of subsets J (at most 2^n): a union of L proper subspaces in a vector space of dimension r has at most L p^{r−1}<p^r points for L<p. The containment W_S⊂im A_J is determined entirely by the equality

$$
\operatorname{rank}(A_J)-\operatorname{rank}(A_{S^c,J})
=\operatorname{rank}(A)-\operatorname{rank}(A_{S^c,:}).
$$

This follows from rank-nullity for coordinate projection onto S^c restricted to each image. All the submatrix ranks of an integer matrix stabilize upon reduction modulo sufficiently large primes: keep a nonzero maximal minor for each submatrix, avoid their finitely many prime divisors, and use vanishing of all larger minors over Z. There are finitely many support-cardinality ratios. Hence h_Q(A)=h_R(A)=h_{F_p}(A) for every sufficiently large prime p, with the analogous statement for A^T. QED.

This exposes why coefficient quantification is more than testing a single field but does not by itself solve conditioning: the common lifting support can grow with |S| and does not bound the norm of the lifting uniformly.

## 3. Rigorous counterexample to the one-sided principle

Let T_L be the complete rooted binary tree of depth L. Construct A_L with columns indexed by its vertices, one row per directed edge v→w imposing x_v−2x_w, and one row per leaf imposing x_leaf. Every row/column has ≤3 nonzero entries, coefficients in {0,±1,±2}.

Over every field, A_L is injective: leaf equations set the leaves to zero; propagate upwards. If the support of x contains I internal vertices and J leaves, the number of edges from a supported parent to an unsupported child is at least 2I−(I+J−c), where c is the number of components of the nonempty supported forest. Each such row is nonzero over any field. The J supported leaf rows are nonzero too. Thus |A_L x|_0≥I+c and also ≥J, so h_F(A_L)≥1/2 over **all fields**, including characteristic two.

Over R set x_v=2^{-depth(v)}. Every edge equation vanishes, and

$$
\|x\|_2^2=\sum_{j=0}^{L}2^{-j},\qquad
\|A_Lx\|_2^2=2^{-L}.
$$

Therefore σ_min(A_L)≤2^{-L/2}, which tends to zero. One-sided Hamming expansion is insufficient even if uniform over every field and with trivial input kernel.

The opposite expansion fails. Because A_L is injective, A_L^T is onto over Q. Let y=e_root. Any preimage z with A_L^T z=e_root has support component containing the root in the bipartite support graph. Components away from the root may be deleted because their contributions are zero on all touching output vertices. Pair the remaining equality with the real vector x defined above. Edge rows have zero pairing with x, so a selected leaf row is necessary. Any connected support linking the root to a leaf uses at least L edge rows and one leaf row. Conversely taking coefficients 1,2,…,2^{L−1} on one root-to-leaf path and 2^L on its leaf row solves the equation. Thus the minimum support is L+1 and h_Q(A_L^T)≤1/(L+1).

**Signed-unit strengthening.** Each term −2x_w can be replaced by −x_w−z_w with a new auxiliary variable z_w (for each nonroot w) and equality row z_w−x_w. If β original modified rows and ε equality rows are nonzero, then |A_L x|_0≤β+ε. The preceding h bound gives |x|_0≤2(β+ε); also |z|_0≤|x|_0+ε. Hence the augmented matrix is injective and has h_F≥1/5 over all fields. It has only entries 0,±1 and bounded row/column degrees. Assign z_w=x_w=2^{-depth(w)} to the real approximate mode: residual energy is unchanged and the norm is no smaller. The one-sided counterexample persists even with unit signed coefficients. This is a bounded sparse integer matrix example, not a claim that it is itself a simplicial boundary matrix.

## 4. Proven cases for two-sided expansion: bounded rank deficiency

**Theorem.** For (D,B)-sparse A, if h_Q(A^T)≥η and k=dim ker_Q A is bounded, then σ_min^+(A_R) has a positive lower bound depending only on D,B,η,k. The transposed assertion holds if dim ker A^T is bounded and h_Q(A)≥η.

**Proof.** Choose a maximal independent column set, giving submatrix C with r=rank A columns and the same image as A. The difference between the number of columns of A and C is k. For each coordinate i∈[r], solve C^T z_0=e_i over Q, possible since C^T is surjective. The vector y=A^T z_0 has support at most k+1. Hence by the expansion hypothesis there is z with A^Tz=y and support at most L=max(1,ceil((k+1)/η)). In particular C^Tz=e_i.

Take a minimal-support preimage z_i under C^T of e_i, with ≤L nonzero entries. Its selected columns of C^T must be independent (otherwise a linear relation allows removal of a nonzero coordinate). Some square row minor on these columns is nonsingular. Cramer's rule, using bounded integer coefficients and an integer nonzero determinant of magnitude at least one, bounds every coordinate of z_i by M_L=L!·max(1,B)^L. Moreover its support must be connected to output coordinate i in the bipartite graph of C^T induced by the selected input vertices and all their incident output vertices: an unrelated component can be deleted because it contributes zero on every output coordinate. Consequently every selected input vertex is within graph distance ≤2L of i. The graph has degree ≤D.

Stack these preimages as a matrix R, so C^T R=I_r. Every column of R has ℓ¹ norm ≤L M_L. Every row is supported only on output labels within radius 2L, hence has ℓ¹ norm ≤(D+1)^{2L+1}M_L. Therefore

$$
\|R\|_{2\to2}\le M_L\sqrt{L(D+1)^{2L+1}}.
$$

For u∈R^r, u=R^T C u, so C has smallest singular value at least the reciprocal of this bound. Since A A^T≥C C^T and the two matrices have the same image, σ_min^+(A)≥σ_min(C). QED.

In particular any counterexample to the conjecture with positive two-sided expansion must have both nullity and cokernel dimension tending to infinity. This conclusion includes arbitrary rectangular full-row or full-column-rank matrices as special cases, and is stronger than an empirical finite-size test.

## 5. Proven case with unbounded but local kernels

**Theorem.** Even if the dimensions of the kernels grow, assume ker_Q A^T is the direct sum of subspaces supported on disjoint coordinate blocks of uniformly bounded size K (the blocks partition the row coordinates, with zero subspaces allowed). If h_Q(A)≥η, then σ_min^+(A_R) has a uniform positive lower bound depending on D,B,η,K. A symmetric version holds for ker A and h_Q(A^T).

**Proof.** On each row block I, the orthogonal complement of the block-local kernel is the column span of the row-restricted matrix A_{I,:}; select an independent basis of integer columns from this matrix. Define Q blockwise to have these basis vectors as rows. Entries of Q are integers bounded by B, and each block has ≤K rows and columns. The map Q is injective on im A, and the number of rows of Q equals rank A. Thus QA has full row rank and ker QA=ker A. Since every nonzero block of a vector y∈im A maps to a nonzero block, |y|_0≤K|Qy|_0. It follows that h_Q(QA)≥η/K (where the subscript Q of h denotes the rational field, not the matrix Q). QA is a sparse integer matrix with row/column degree and entry bounds depending only on D,B,K. Apply Section 4 in its full-row-rank version to QA. For x orthogonal to ker A, ||Ax||≥||QA x||/||Q||, and ||Q||≤KB. QED.

Thus counterexamples require genuinely nonlocal geometry on both sides, not simply large kernel dimension. This is the next research axis: prove a decomposition theorem from double support expansion, or build a nonlocal counterexample.

## 6. Conditional analytic consequences: local determinant laws

For a sequence A_n with bounded D,B, take the symmetric integer block operator H_n with diagonal blocks zero and off-diagonal blocks A_n and A_n^T. Its eigenvalues are ± the nonzero singular values plus zeros. The empirical spectral measure μ_n normalized by the total number of row and column coordinates is supported on [−DB,DB]. If the labeled bipartite support graphs of A_n converge in the Benjamini–Schramm sense, all normalized trace moments of H_n converge (each moment is a bounded local closed-walk statistic). Polynomial approximation yields weak convergence to the limiting spectral measure μ.

If TACP holds and both expansion constants have uniform lower bound η, all these measures have support avoiding (−γ,γ) except zero. The normalized kernel dimension and log-nonzero determinant are then continuous local-limit statistics: use continuous functions equal to 1 at zero and zero outside the open gap for the kernel, and equal to log|t| outside the gap and zero at zero for the log determinant. In particular

$$
\lim_n \frac{\log\prod_{\sigma_j(A_n)>0}\sigma_j(A_n)}{m_n+n_n}
=\tfrac12\int_{t\ne0}\log|t|\,d\mu(t).
$$

The same argument yields uniform approximation by finite-radius statistics once a quantitative γ is available. For example, on the spectrum the kernel projection is uniformly approximated by (I−H_n²/M²)^l with M>DB: the error outside zero is ≤(1−γ²/M²)^l. Polynomial approximations to the continuous cutoff logarithm similarly control the determinant density. For finite-cover towers of fixed complexes or fixed group-ring matrices with the specified support-cofilling hypothesis and local convergence, this proves the corresponding nonzero spectral determinant approximation. Under the usual extra acyclicity etc. hypotheses it also controls the spectral factors appearing in L² torsion. It does not solve the unrestricted Lück determinant approximation or torsion growth conjectures, and kernel masses alone were already known to converge for broad integer local-limit settings.

## 7. Literature, red team, grade

- [Wagner, Bourbaki survey on coboundary expansion](https://www.bourbaki.fr/TEXTES/Exp1187-Wagner.pdf) and [Kaufman–Oppenheim high-dimensional expansion distinctions](https://arxiv.org/abs/1907.01259): familiar one-sided higher-dimensional Cheeger analogues can fail. Our assertion is the two-sided common-support condition on the *same* matrix and its transpose over Q/large prime fields, not merely separate expansion of adjacent chain maps over F₂. 
- [CCC 2025 all-group coboundary expansion](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.7/LIPIcs.CCC.2025.7.html), [CCC 2026 local spectral and coboundary constructions](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.26/LIPIcs.CCC.2026.26.html), [ICM 2026 higher property T survey](https://epubs.siam.org/doi/full/10.1137/25M1806983), [2026 cubical quantum LTC](https://arxiv.org/abs/2610.00525) highlight nearby but distinct questions.
- [Abért–Thom–Virág local spectral approximation](https://users.renyi.hu/~abert/luckapprox.pdf) and [Lück on uniform spectral density and determinant approximation](https://ems.press/content/serial-article-files/36990) give the inherited analytic background. Local convergence alone need not justify continuity of the logarithm at zero.

Attempts to square the one-sided counterexample, A=B B^T with B tall injective, fail: choose the small syndrome B e_i whose preimage requires solving B^T z=e_i; the long-filling obstruction is inherited. Adding copies or tensoring with local full-rank blocks does not automatically repair both sides. The restricted theorems and the signed-unit counterexample clarify the difficult regime; no actual general counterexample or proof was found in this focused pass.

The full principle would be a structural transfer law connecting discrete exact repair, real analytic conditioning, and homological determinant approximation. Its SSS aspiration depends on demonstrating that the double expansion hypothesis covers major natural geometric families rather than only specially engineered matrices. We do not yet certify that breadth. Current grade S*, with the exact proofs and failure mechanisms above.
