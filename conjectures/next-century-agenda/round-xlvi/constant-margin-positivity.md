# Compact real positivity versus small algebraic proofs: constant-margin linear degree obstruction

Corridor 3 pre-flight calibration. The random-XOR low-degree mechanism has established antecedents (e.g. Schoenebeck's Lasserre lower bounds); the precise continuous-box, fixed-margin and coefficient-norm comparison below is proved directly. It does not assert an unrestricted IPS or Cone Proof System circuit-size lower bound.

## 1. Statement

There exist cubic multilinear polynomials Q_n in n variables, over Q, for all sufficiently large n, with:

- 1/16≤Q_n(x)≤1 on the whole real cube [0,1]^n;
- circuit size O(n), coefficient ℓ¹ norm ≤14, and dimension-independent bounds on ordered absolute sums of all derivatives of each positive order;
- an associated inconsistent Boolean equation system having placeholder-linear IPS refutation size O(n) over Q;
- every expanded Putinar certificate of Q_n−1/32≥0 from generators x_i(1−x_i) having degree Ω(n), and every Schmüdgen preordering certificate with the linear box generators x_i,1−x_i also having degree Ω(n).

Here certificate degree is the maximum total degree of each summand with its multiplier. The preordering lower bound is sharp in order, since positive multilinear functions have a degree-n tensor Bernstein certificate. No lower bound on circuit-compressed positivity expressions is inferred.

## 2. Random constraint family with two deterministic properties

Use signs y_i∈{−1,1}, m=4n, independently sample m rows A_j uniformly from all three-element subsets of [n] and signs b_j fair independent. Each equation is y^{A_j}=b_j. With probability tending to one two properties hold.

**Gap.** Every assignment violates at least m/16 equations. For any fixed assignment the number violated is Bin(m,1/2). The chance of at most m/16 violations is at most (m+1)(16e)^{m/16}2^{−m}, by binomial coefficient bounds and monotonicity up to m/2. Union over 2^n assignments still tends to zero (16e<64 and m=4n).

**Local odd-boundary expansion.** Fix δ=2^{−44}. Every nonempty set of t≤δn rows has odd symmetric-difference support of size ≥t/2. Indeed if its odd-support size is <t/2, the number of vertices in its union is ≤floor(7t/4): each even vertex is counted at least twice and each odd one at least once among 3t incidences. For s=floor(7t/4), union bound the bad event for t rows by
$$ {4n\choose t}{n\choose s}
\left(\frac{{s\choose3}}{{n\choose3}}\right)^t
\le [1024(t/n)^{1/4}]^t. $$
If s<3 the bad probability is zero. Otherwise use (s/n)^3 for the ratio, binomial bounds (4en/t)^t,(en/s)^s, and s≤7t/4; combining gives at most (4e)^{t}e^s(7/4)^{3t-s}(t/n)^{2t-s} ≤ the displayed bound. For t≤√n the bound is at most (1024 n^{-1/8})^t; for t>√n up to δn the base is ≤1/2 by choice of δ. Both sums tend to zero.

Thus good families exist. Fix one for each sufficiently large n, e.g. lexicographically first in a fixed finite enumeration; no claim of efficient uniform generation of this extremal family. All following arguments are unconditional for every such good family.

## 3. Exact pseudoexpectation and degree barrier

Set d=floor(δ n/16), L=4d; for sufficiently large n, d≥3. Work first in the quotient y_i²=1, where monomials reduce to squarefree supports S and multiplication uses symmetric difference. For every |S|≤2d define the linear functional
$$ \widetilde E[y^S]=
\begin{cases}
\prod_{j\in U}b_j &\text{if }S=\triangle_{j\in U} A_j,\ |U|\le L,\\
0 &\text{otherwise.}
\end{cases} $$
The witness U is unique: two would give a nonempty symmetric-difference row set of size≤2L≤δn and zero odd boundary, impossible by expansion. The empty witness gives Ẽ1=1.

For supports |S|,|T|≤d, define S~T if S△T has a witness. Reflexive and symmetric; transitivity follows by combining two witness row sets into U△V (size≤2L), whose odd boundary is the final difference of size≤2d. Expansion bounds its size by 4d=L, so it is again a witness. Signs multiply under symmetric difference, since b_j²=1. Thus the matrix Ẽ[y^S y^T] on monomials of degree≤d splits, by equivalence classes, into signed rank-one positive semidefinite blocks: choose a base support in each class and assign each monomial the sign of its witness to that base. Matrix entries in the class are pairwise products of these signs, and across classes are zero. Hence Ẽ[p²]≥0 for every real polynomial of degree≤d.

For any row j and monomial y^S with original multiplier degree≤2d−3, the two supports S and S△A_j have size≤2d. A witness U for one gives witness U△{j} for the other, initially of size≤L+1≤2L but expansion bounds it by 4d=L. Thus either both are absent or the signs differ by b_j. Consequently
$$ \widetilde E[(y^{A_j}-b_j)y^S]=0. $$
Linearity gives all truncated equality multiples. The Boolean square relations hold automatically by the initial squarefree reduction. This is an exact degree-2d pseudoexpectation, not a simulated distribution of actual satisfying assignments.

Now set y_i=1−2x_i and
$$ Q_n(x)=\frac1{2m}\sum_{j=1}^m\left(1-b_j\prod_{i\in A_j}(1-2x_i)\right). $$
At vertices it is the violation fraction, between 1/16 and 1. Each row is multilinear, so for any x in [0,1]^n its value is the expectation of the vertex polynomial under independent Bernoulli coordinates of means x_i. Thus the same bounds hold on the full continuous cube. The circuit size is O(m+n)=O(n). For coefficient norm, each product has ℓ¹≤3³=27, hence the average polynomial has ℓ¹≤(1+27)/2=14. On the cube |1−2x_i|≤1 and derivatives of each factor have magnitude two. Summing abs values over ordered coordinate derivatives gives at most 3 at order one, 12 at order two, 24 at order three, and zero higher orders (per-row 3·2/2, 3·2·4/2, 3!·8/2). These bounds are independent of n.

The pseudoexpectation transfers by the affine substitution x_i=(1−y_i)/2, preserving degree, annihilating x_i²−x_i. Each term of Q vanishes under it, even after multiplication by any polynomial of degree≤2d−3. In particular Ẽ[Q−1/32]=−1/32.

## 4. Strict positivity certificate obstruction and optimal order

Suppose a Putinar certificate
$$ Q-1/32= s_0+\sum_i s_i x_i(1-x_i) $$
exists, with s_i sums of real squares and total summand degrees≤2d. The first term has nonnegative pseudoexpectation (each square has degree≤2d; its summands have degree≤d, since top squares cannot cancel); all other terms vanish by the Boolean ideal. This contradicts the negative value. Thus coefficient norm, uniform derivative bounds, fixed degree and fixed positive margin cannot guarantee sublinear degree as the number of variables/generators grows.

For the linear box preordering, a summand p² times a product of distinct linear generators x_i or (1−x_i) is congruent in the Boolean quotient to (p times that product)² because each generator is idempotent there. If the original summand degree≤d, the latter squared polynomial has degree≤2d, so its pseudoexpectation is nonnegative. The same contradiction yields a linear degree lower bound for Schmüdgen certificates. This argument also allows products containing both x_i and 1−x_i (then the term is zero in the quotient).

The preordering upper bound has the same order n: the exact tensor Bernstein interpolation identity for any multilinear polynomial P is
$$ P(x)=\sum_{v\in\{0,1\}^n}P(v)\prod_{v_i=1}x_i\prod_{v_i=0}(1-x_i). $$
Proof by independent Bernoulli expectation, or successive affine interpolation. For P=Q−1/32 every coefficient P(v)>0; each term is permitted by the linear-generator preordering with a nonnegative constant (a square) multiplier and degree n. So the degree dependence on growing dimension cannot be removed even in the cubic, fixed-margin regime. This does not bound the size of a compressed circuit representing the exponentially many terms.

A limited rational-denominator variant follows: if (Q−η)s=q+box/Boolean terms with q,s SOS, η>0 and all degrees sufficiently small for the pseudoexpectation evaluation, then Ẽ(Qs)=0 implies −η Ẽs=Ẽq≥0, hence both are zero. All squared denominator summands lie in the truncated moment kernel. In particular a denominator whose positive lower bound is itself certified at sufficiently low degree cannot evade this barrier. Arbitrary positive denominators with no low-degree certificate may evade it; we claim no general Hilbert-17th denominator lower bound.

Under the standard expanded monomial-size measure one can also use [Atserias–Hakoniemi 1811.01351](https://arxiv.org/abs/1811.01351) size–degree tradeoff. Consider the inconsistent Boolean system with inequalities 1/64−Q≥0 and Boolean equalities x_i²=x_i. The same pseudoexpectation is feasible through degree 2d: Ẽ[p²(1/64−Q)]=(1/64)Ẽ[p²]≥0 whenever the product degree≤2d. A low-degree SOS refutation is impossible. A Putinar certificate for Q−1/32≥0 gives a refutation by adding 1/64−Q and scaling by 64, replacing x_i(1−x_i) by the signed Boolean equality. The coefficient/constraint degrees are constant; the published Boolean size–degree result then upgrades the Ω(n) refutation-degree bound to exp(Ω(n)) in the standard expanded monomial-size measure. This uses the cited classical theorem only and concerns standard expanded representations, not circuit-compressed positivity.

## 5. A linear-size exact IPS refutation of the associated XOR system

The gap implies inconsistency of the underlying linear equations over F₂ (encode y_i=(−1)^{z_i}, b_j=(−1)^{rhs_j}). Gaussian elimination gives a subset U of rows with zero odd boundary but sign product −1. Write M_j=y^{A_j}, P=∏_{j∈U} M_j. The elementary telescoping identity
$$ P+1=\sum_{j\in U} (M_j-b_j)\left(\prod_{i<j,\ i\in U}M_i\right)\left(\prod_{i>j,\ i\in U}b_i\right) $$
follows by adding and subtracting consecutive partial replacements. Each variable appears an even number of times in P, so P=∏_i y_i^{2e_i}. A second telescoping identity expresses P−1 as a sum of (y_i^{2e_i}−1) times products of the preceding factors; factor
$$ y_i^{2e_i}-1=(y_i^2-1)\sum_{k=0}^{e_i-1}y_i^{2k}. $$
Subtracting the second expression from the first and dividing by two gives a certificate of 1 in the ideal of XOR equations and Boolean square equations. Compute prefix products, individual monomials, and each displayed geometric sum by shared arithmetic gates; total gates O(m+n+∑e_i)=O(n) since ∑2e_i=3|U|≤12n. Replacing equations by independent placeholders gives a linear-in-placeholders IPS refutation with value zero when placeholders are zero and value 1 on actual equations. In 0/1 variables use y_i²−1=4(x_i²−x_i); rational constants of bounded bit size suffice.

This is a small exact ideal proof of the Boolean inconsistency, and a large expanded real positivity certificate for the same gap source. They are not identical logical statements on the continuous cube (the unconstrained complex equations need not be infeasible); the comparison is a rigorously specified transfer obstruction. It cannot by itself imply NP≠coNP, a deterministic PIT result, Quantum PCP, or an unrestricted IPS lower bound. See the strong comparator literature in the five-gate audit.

## 6. A small exact nontrivial pseudoexpectation calibration

The verifier also uses the ten-vertex Petersen graph, with a sign variable for each of its fifteen edges and a 3-XOR row at each vertex consisting of its three incident edges. Choose one negative vertex sign and nine positive signs. All row product signs multiply to −1 although each edge occurs twice, so the system is inconsistent; the violation polynomial has minimum 1/10 on Boolean vertices (and hence on the box), attained by an assignment obtained by solving the tree edge signs from the leaves with the single remaining violation at the root.

Here the odd-boundary support of a set of rows is its graph edge cut. An exact enumeration of the 2^10 vertex subsets confirms that a cut of ≤4 edges has a side of at most two vertices. On degree≤4 supports define the witness moment using that unique small side (including empty), and zero on supports not of this type. Combining two small sides gives size≤4<5, so if the resulting cut has size≤4 the symmetric difference itself is again the small side; toggling one vertex gives size≤3<5 and the same conclusion for a degree≤1 constraint multiplier. Hence the monomial matrix on degree≤2 is exactly a signed rank-one block PSD matrix, while each 3-XOR row (and every degree≤1 multiplier) has pseudoexpectation zero. The verifier independently checks all these finite identities and the actual minimum. This finite model is not the asymptotic random expansion proof, but supplies a nontrivial exact degree-four instance of the same mechanism.
