# A local square-root bound and a sharp threshold for networks of residue constraints

**Conditional consequences and exact equivalences · 18 December 2026**

Suppose every vertex of a finite graph gets its own list of field elements. Each edge independently specifies a desired quadratic character of a difference. How many conditions can each variable tolerate before the system stops behaving like independent fair coins?

The difference-character part of [question 10](10-local-square-root.md) predicts a sharp threshold at **one bit of constraint per bit of list size** for uniform counting with arbitrary lists. Below it, even in a system of unbounded size, the relative change from imposing **one more constraint**, given all the others, is close to the independent prediction. An explicit star breaks that conclusion above the threshold. For general characters, a single integer count on closed walks is equivalent to the entire difference-character bound.

The implications below are deterministic. We do not assume independence of any edge events. The uniform square-root input remains conjectural.

## 1. A finite, size-independent estimate

Fix an integer $q\ge2$ and a finite simple graph $G$. Let $L_i$ be a nonempty list of size $n_i$ at vertex $i$. An edge $e=ij$ has an arbitrary zero-one acceptance matrix $W_e$ on $L_i\times L_j$. Assume the following one constant $T$ works on every edge and all nonempty sublists $A,B$ of sizes $a,b$:

$$
\left|\sum _ {A\times B}(W_e-1/q)\right|
 \le T\sqrt{ab\max(a,b)}.
\tag{1}
$$

Count satisfying assignments with repeat values allowed, writing their number as $Z(G)$, and put

$$
s_i=T\sqrt{q^{d_i+1}/n_i},\qquad s=\max_i s_i,
\quad d_i=\deg_G(i).
$$

Define $C_q=(1-q^{-1/2})^{-1}$ and $B_i=C_q s_i+\sum _ {j\sim i}s_j$. If $4\max_i B_i\le 1/2$, then **every** subgraph on the same lists has a solution. For each edge of $G$,

$$
\left|\frac{qZ(G)}{Z(G-e)}-1\right|\le 2(s_i+s_j).
\tag{2}
$$

The conclusion holds also in any subgraph using its own degrees. In particular,

$$
\left|\log\frac{Z(G)}{q^{-|E(G)|}\prod_i n_i}\right|
\le 4 C_q\sum _ {i:\thinspace d_i>0}s_i.
\tag{3}
$$

For each vertex the number of extensions **on average over uniform satisfying assignments of the rest** satisfies

$$
\frac{Z(G)}{Z(G-i)}\ge n_i q^{-d_i}/2.
\tag{4}
$$

An adversary who fixes all neighbors to particular values is outside this statement.

**Proof.** For fixed satisfying values on $G-\lbrace i,j\rbrace$, let $a,b$ count remaining choices for $i,j$ ignoring their mutual edge. The possibilities form a rectangle because the graph is simple. Empty rectangles cost nothing. Sum (1), using $\sqrt{ab\max(a,b)}\le a\sqrt b+b\sqrt a$ and Cauchy–Schwarz. Since $\sum a=Z(G-j)$, $\sum b=Z(G-i)$ and $\sum ab=Z(G-e)$, we obtain

$$
|Z(G)-Z(G-e)/q|
\le T\sqrt{Z(G-e)}\big(\sqrt{Z(G-i)}+\sqrt{Z(G-j)}\big).
\tag{5}
$$

Induct on edge count, with the empty graph immediate. By (4) for $G-e$, $Z(G-i)/Z(G-e)\le 2q^{d_i-1}/n_i$ and likewise for $j$. This gives (2) with $\sqrt2$ in place of 2, hence positivity. To obtain (4) for the new graph, peel its edges incident to $i$ in any order. At the step when the degree of $i$ drops to $k-1$, the endpoint $i$ contributes $s_i q^{(k-d_i)/2}$ to the right side of (2) before the factor two, and the other endpoint contributes at most its original $s_j$.

Summing the relative errors gives at most $2B_i\le1/4$. The product of the lower factors is at least one minus their total error. This proves (4), with room to spare. Finally peel every edge of $G$. Each vertex now contributes at most $C_qs_i$ over the entire sequence. Use $|\log(1+t)|\le2|t|$ for $|t|\le1/2$ to get (3).

This is a local conclusion even when the right side of (3) grows. Under the uniform satisfying measure, conditioning on the other vertices leaves a vertex uniform on its feasible list. The probability of any particular value at $i$ is at most $Z(G-i)/Z(G)\le 2q^{d_i}/n_i$. The same bound applies to the probability of each collision $x_i=x_j$ by fixing all other values. If at most $h$ vertices occur and $h^2\max_i q^{d_i}/n_i=o(1)$, a $1-o(1)$ fraction of all solutions are injective by the union bound. This also handles zero-avoidance.

## 2. From finite fields to uniform solvability

Write $p$ for an odd prime. For $q\mid p-1$ choose any character of exact order $q$ on each edge and a nonzero target value in its image. Test

$$
\chi_e(Axy+Bx+Cy+D)=\xi_e,\qquad AD-BC\ne0.
$$

Coefficients may vary by edge. Orient each edge once to specify its input order. For nonprincipal characters $\rho$ of order dividing $q$, let $T_q$ be the largest, over all such $\rho$ and all submatrices of the full difference table $(\rho(x-y))$, of operator norm divided by the square root of the larger side size. Then (1) holds with $T=T_q+2$.

Indeed off at most one row, the argument is $(Ax+C)(y-\phi(x))$ with $\phi(x)=-(Bx+D)/(Ax+C)$ injective there. The row factor gives only a unit phase. Expand the indicator as $q^{-1}\sum _ {h=0}^{q-1}\xi_e^{-h}\chi_e^h$ with even the principal character zero at zero. The principal term differs from the constant average on at most a matching in that rectangle. The exceptional row and the matching cost at most twice the scale in (1). All other terms have the stated operator bound.

For fixed $q$, the difference case of 10 would give $T_q=p^{o(1)}$. To see why the permitted rank correction disappears, take $P _ {xy}=\rho(x-y)$ and let $\Lambda$ denote the local operator ratio. The full Gram is $pI-J$. If $\mathrm{rank}D\le r$, average $D$ over simultaneous translations to obtain $\bar D$. Convexity gives $\Lambda(P-\bar D)\le\Lambda(P-D)$. Every entry of $\bar D$ is bounded by $\Vert D\Vert _ {\ast}/p\le r(1+\Lambda(P-D))/\sqrt p$ by trace pairing with a permutation and the full operator bound. Hence $\Lambda(P)\le r+(1+r)\Lambda(P-D)$.

**Conditional prediction.** Fix $\alpha,\epsilon>0$ and $q$. For all sufficiently large admissible primes suppose

$$
n_i\ge p^\alpha,\qquad d_i\le (1-\epsilon)\log_q n_i
$$

at every vertex. Under the difference bound, $s\le p^{-\alpha\epsilon/2+o(1)}$ and every $B_i$ tends to zero since degrees are logarithmic. This is uniform over all graph sizes, all lists, all edge formulas and all targets. The graph has a solution, and each one-edge conditional probability is $q^{-1}(1+O(p^{-\alpha\epsilon/2+o(1)}))$. If $h\le p^{\alpha\epsilon/2-\gamma}$ for any fixed $\gamma>0$, (3) and the collision bound give the uniform asymptotic

$$
Z _ {\rm injective}=(1+o(1))q^{-|E|}\prod_i n_i .
\tag{6}
$$

In particular every list of size $n\ge p^\alpha$ realizes **each labeled pattern** on $k\le(1-\epsilon)\log_q n$ vertices with the random-model count. For $q=2$, differences and $p\equiv1\bmod4$, this includes every induced graph on those vertices in every such induced subgraph of the Paley graph. With $xy+1$ and lists of nonzero elements it gives $(1+o(1))n^k/(k!2^{\binom k2})$ unordered $k$-subsets in which every pair product plus one is a nonzero square. The two rules can also be mixed edge by edge.

**Sharp failure for lists.** Choose $n=\lfloor p/(3q)\rfloor$ and a star with $d=\lceil(1+\epsilon)\log_q n\rceil$ leaves. Put $0$ in the center list. Take every leaf list inside the target class $\chi(y)=1$ and require $\chi(y-x)=1$ on each edge. The center value zero alone gives $n^d$ assignments versus the benchmark $n^{d+1}q^{-d}$. Even injective choices among the leaves give $(1-o(1))n^d$. The ratio diverges. Moreover the product of the $d$ insertion ratios $qZ(G_j)/Z(G _ {j-1})$ is at least $q^d/n$, so some edge on the way has ratio at least $q^{\epsilon/(1+\epsilon)}$. This refutes uniform convergence of the insertion ratios above the threshold. To put the failing instance specifically above the threshold, choose the full star with identical leaf lists. Its successive counts are moments of the number of admissible leaf values as the center varies. They are log-convex by Cauchy–Schwarz, hence the last ratio is largest. The example does not show failure of mere existence above this threshold.

## 3. An equivalent test with a single subset and a single length

Now take **all** nonprincipal characters for each $p$ and write $T _ {\ast}$ for the maximum of their local ratios. There is a test without characters, weights, separate row and column sets, or auxiliary multiplicative sets. Fix $k=\lceil\log p\rceil$ with the natural logarithm. For a subset $S$ of size $n\ge 2$, consider all closed walks

$$
x_1,y_1,x_2,y_2,\ldots,x_k,y_k,x _ {k+1}=x_1
$$

in $S$ with adjacent vertices distinct. Repetitions at nonadjacent times are essential. Let $N$ count these walks, and $C$ count those with

$$
\prod _ {i=1}^k(x_i-y_i)=\prod _ {i=1}^k(x _ {i+1}-y_i)
$$

in the field. Form the integer $D=(p-1)C-N$. Then

$$
D\ge0,\qquad
\frac{T _ {\ast}}{\sqrt2}\le
\max_S\left(\frac{D}{n^k}\right)^{1/(2k)}
\le [p(p-2)]^{1/(2k)}T _ {\ast} .
\tag{7}
$$

Indeed $N=(n-1)^{2k}+n-1$ by the eigenvalues of $J-I$. Multiplicative orthogonality, subtracting the trivial character, gives

$$
D=\sum _ {\rho\ne1}\mathrm{tr}\left((P _ {\rho,S}P _ {\rho,S}^{\ast})^k\right)
$$

for the square difference matrix on $S$. Both orientations in the product use $x-y$. Each term is between the largest singular value to the power $2k$ and $n$ times that quantity. Any rectangle is contained in the square on its union of size at most twice its larger side. This proves (7). The upper factor is at most $e$. Thus the prediction that this **one integer statistic** is at most $p^{o(1)}$ after the indicated normalization and root is equivalent to the difference case, with constants uniform in character order. It does not imply the full quantified statement by any argument here.

A different interpretation uses a Markov chain on $S\times\mathbb F_p^\times$. At each step move to a uniformly chosen different vertex. On odd steps multiply a running product by old vertex minus new vertex. On even steps divide by new vertex minus old vertex. Start uniformly in $S$ with product one. Given return to the initial vertex after $2k$ steps, the probability of product one is $C/N$. Formula (7) controls its excess over $1/(p-1)$, even though individual steps are deterministic in the multiplier once the edge is known.

## 4. Relation to existing questions

[Kim, Yip and Yoo, *Paley-like quasi-random graphs arising from polynomials*, §2](https://arxiv.org/pdf/2405.09319#page=6) ask about the clique side specifically for the Diophantine graph, distinguishing it from the larger of clique and independence numbers. Their [hypergraph paper, Theorem 1.7 and Corollary 1.8](https://arxiv.org/pdf/2503.19603#page=5) gives counts with explicit dependence on the tuple size for a wider class. [Yip and Yoo, Theorem 1.1](https://arxiv.org/pdf/2406.00310#page=2) treat sparse polynomials. These results have different hypotheses. Here we restrict the polynomial family and assume a strong unproved local bound to handle arbitrary lists, mixed constraints and logarithmic maximum degree. We do not extend (5) to arbitrary hypergraphs. Another constraint on the same pair can destroy the rectangle left after the other vertices are fixed.

Run `python3 -B verify_patterns.py` with the standard library. The program checks 768 edge deletions across four primes by independent enumeration of subgraph counts and remaining rectangles. For closed walks it computes an integer histogram of all nonzero product ratios by convolution, testing all 5,196 subsets of size at least two containing zero for $p=5,7,11,13$. It checks 211 of these by direct walk enumeration as well. Translation takes every nonempty subset to one containing zero. Finally it tests four stars with repeated leaf lists. At $p=4093$, $n=682$ and $d=20$, the final conditional probability exceeds $1997/2000$. The ratio for a star with $d$ leaves is $2\sum_x d_x^d/(n\sum_x d_x^{d-1})$ where $d_x$ counts legal leaf values. The denominator includes the free leaf.

The graph argument uses only a rectangle bound. The closed-walk identity uses a trace moment and basic orthogonality. This draft makes no claim of priority. Tests in [the companion program](verify_patterns.py) and [its output](verify_patterns.txt) concern finite instances only.
