# A connected rank-2-block family with exponential normalized edge bottleneck

A quantitative law must specify its clock. The simple unweighted full-quadratic graph and the **row-pair heat-bath** chain are not the same normalized walk when the number of legal redivisions varies with the chosen rows. We give an exact exponential separation on one elementary connected matroid family, rather than an abstract graph countermodel.

## 1. Carrier and exact cut

Let $M_0$ be rank two with parallel classes $A=\{a,a'\}, B=\{b,b'\}, C=\{c\},D=\{d\}$. Its bases are precisely two-element sets in different classes. Use three ordered rows, each a basis, partitioning all six labeled elements. There are 60 such ordered divisions: among 90 ordered divisions of six into pairs, exclude those containing $aa'$ or $bb'$ (18 each), add their overlap 6. For any $q\ge1$, take direct sum of $q$ disjoint copies of $M_0$, rank $r=2q$, with $k=3$. The state space is the Cartesian product of the 60-state spaces, of size $60^q$. Edges are as in the central probe: arbitrary redivision of two rows, not necessarily one-element exchanges.

Let $S$ consist of states whose third row contains the specifically labeled pair $\{a,b\}$ in every block. Its complement within each block has one element in each of the four classes. Thus there are 6 choices for row 1 and row 2 in each block, so $|S|=6^q$. The induced graph is a clique, since row 3 is fixed and pair (1,2) can undergo any redivision across all blocks.

For a fixed local row 1 in this complement, the number of legal ordered redivisions of rows (1,3), counting the current one, is 6 when row 1 is $\{c,d\}$, 4 in the other five cases. Indeed four distinct classes give all six two-element splits; exactly one or two repeated classes each give four. Therefore summed over the six local choices it is exactly 26. Across blocks the redivision count is the product of these local counts. Excluding the identity redivision leaves count sum $26^q-6^q$ over $S$. Any nontrivial (1,3) redivision changes the third row and exits $S$; same by symmetry for (2,3). A distinct target changes exactly two rows, so the moves for different row pairs do not double-count it. Exact cut and degree volume are
$$
 |\partial S|=2(26^q-6^q),\quad
 \mathrm{vol}(S)=6^q(6^q-1)+2(26^q-6^q).
$$
The analogous sets fixing row 1 or 2 to that same labeled set are mutually disjoint and disjoint from $S$, with equal degree volume by row symmetry. Thus $\mathrm{vol}(S)\le\mathrm{vol}(\Omega)/3$.

For the discrete simple edge walk (stationary mass proportional to degree), conductance is $|\partial S|/\mathrm{vol}(S)$ on this cut. The normalized Laplacian gap satisfies
$$
 \lambda_{\rm norm}\le\frac{|\partial S|}{\mathrm{vol}(S)(1-\pi_{\rm deg}(S))}
 \le\frac{3(26^q-6^q)}{36^q-6^q+2(26^q-6^q)}
 =O((13/18)^q).
$$
The first inequality is the Rayleigh quotient of the indicator minus its stationary mean. This is an exponential-in-rank **upper bound** on a nonzero normalized gap in an actual connected full-quadratic fiber. It rules out a universal inverse-polynomial normalized simple-edge-gap bound in $r,k$.

Likewise use the continuous-time symmetric generator $L/\Delta_{\max}$, uniform stationary and total exit rate at most one. Here $\Delta_{\max}\ge6^q-1$, and $\pi_{\rm unif}(S)=10^{-q}$. The indicator Rayleigh quotient gives
$$
 \frac{\lambda_1(L)}{\Delta_{\max}}\le
 \frac{2(26^q-6^q)}{6^q(6^q-1)(1-10^{-q})}
 =O((13/18)^q).
$$
This is a rate-normalized statement. A claim that **raw** $L$ itself has an exponentially small gap does not follow; in fact the exact complementary comparison below goes in the opposite direction.

## 2. Exact base heat-bath spectrum and rate-normalization separation

On the uniform state measure define $P_i$ to be conditional averaging over the two rows other than $i$ given row $i$, i.e. a self-adjoint orthogonal projection. On one block put $H_0=3I-\sum_i P_i$. On q blocks simultaneous pair-resampling bath is
$$
 H_q=\sum_{i=1}^{3}(I-P_i^{\otimes q}).
$$
The discrete bath transition choosing a pair uniformly is $I-H_q/3$. We calculate its exact gap.

Local conditional expectation operator $K$ from functions of one row to functions of another has 13 row bases as states. For each base $U$, let $m(U)$ count legal bases $V$ disjoint from $U$ whose remaining pair is a base. Then
$$
 K(U,V)=\mathbf1_{\{U\cap V=\emptyset,\ E\setminus(U\cup V)\in\mathcal B(M_0)\}}/m(U).
$$
It is self-adjoint with respect to row law $m(U)/60$, and $m(U)=6$ for AB-type (four choices), 4 otherwise. Exact rational characteristic polynomial (computed and independently checked in verify_bottleneck.py) is
$$
 (x-1)(x+1/2)^5 x^2 (x-1/3)^2(x-1/6)^2(x-1/2).
$$
For completeness the computation constructs 13 pairs in lexicographic order, divides each adjacency row by its degree, then applies the identity $B_0=I,\ c_j=-\mathrm{tr}(KB_{j-1})/j,\ B_j=KB_{j-1}+c_j I$. These are the characteristic coefficients by Newton identities, verified also by multiplying the displayed rational linear factors. This is a finite exact determinant certificate over the rationals, not a floating-point spectrum.

Let $T_i$ embed a meanzero row function into the meanzero state space (evaluate it on row $i$); it is isometric. With the three embeddings concatenated, the Gram block $T^*T$ has diagonal identities and off-diagonal $K$. For a row eigenmode of eigenvalue $\kappa$ it has eigenvalues $1+2\kappa$ (symmetric row direction) and $1-\kappa$ twice (orthogonal row directions). The constant row mode is removed on meanzero. Largest such eigenvalue is 2, attained when $\kappa=1/2$; the sum of conditional projections $TT^*=\sum P_i$ has exactly these nonzero eigenvalues (zero if outside the image). Consequently $H_0$ has gap exactly 1. In particular the local full-quadratic graph is connected. The local simple graph and bath have identical support, since each allowed redivision has positive conditional probability.

For product, decompose $L^2(\Omega_0)^{\otimes q}$ orthogonally by specifying which tensor factors are constants and which are meanzero; every $P_i^{\otimes q}$ preserves these sectors. For any nonconstant sector choose one nonconstant factor $j$. Since projections are positive contractions,
$$
 I-P_i^{\otimes q}\succeq (I-P_i)^{(j)}.
$$
Summing gives $H_q\succeq H_0^{(j)}$ on that sector and hence gap at least 1. Equality on a function of a single factor with gap eigenvalue proves $\lambda_1(H_q)=1$. Therefore the uniform pair heat-bath gap is exactly $1/3$, independent of rank! This also proves full graph connectivity for every q; no conjectural White result is needed.

Raw simple graph Laplacian is the sum over row pairs of the clique Laplacians within their redivision fibers, on each of which it equals local clique size times $I-P_i^{\otimes q}$. Every pair fiber size is at least $4^q$. Thus $L\succeq4^q H_q$, giving $\lambda_1(L)\ge4^q$. Indicator Rayleigh quotient also gives the upper $\lambda_1(L)\le2(26^q-6^q)/[6^q(1-10^{-q})]$. The raw graph is fast in its exponentially large total-rate clock, yet rate-normalized simple edges mix exponentially slowly on this family. The pair-uniform bath avoids that specific bottleneck. This is why any purported quantitative transport law must specify normalization and cannot infer it from qualitative White connectivity or a single-basis Lorentzian exchange gap.

The verifier independently enumerates all 60 states and legal pair redivisions, computes the exact $13\times13$ row characteristic polynomial, and checks the cut for q=1,2 by actual graph enumeration and for larger q by exact combinatorial products. No claim of exponentially slow pair-uniform bath, or failure of an unknown raw spectral-gap conjecture, follows.
