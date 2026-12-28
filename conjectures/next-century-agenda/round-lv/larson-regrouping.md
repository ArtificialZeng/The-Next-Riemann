# Exact exchange-defect geometry and minimal repair of Larson's rank-nine binary matroid

We reproduce [Larson 2607.02208v1, Example 1.4](https://arxiv.org/html/2607.02208v1). The nine rows of the $9\times18$ representation over $\mathbb F_2$, in column label order 1,...,18, are

    001100010101000000
    010101000000110000
    000000110000010101
    111100000000000000
    001111000000000000
    000000111100000000
    000000110011000000
    000000000000111100
    000000000000110011

Encode columns by row bits from least significant; column integers are $8,10,25,27,16,18,100,101,32,33,64,65,386,390,128,132,256,260$. Ordered complementary decompositions are $\mathcal V=\{X:|X|=9, X,X^c\text{ bases}\}$. Define $d(X,Y)=|X\setminus Y|$ and $s(X)=\#\{i: |X\cap\{2i-1,2i\}|=1\}$. Let $G_j$ join vertices at exact distance $j$. The single symmetric exchange graph is $G_1$; full quadratic graph for $k=2$ is complete.

**Exact finite certificate.** Enumerate all $\binom{18}{9}=48620$ masks, eliminate selected columns by XOR over GF(2), retain rank-nine and test their complements. There are 14,848 bases and 5,568 ordered complementary decompositions, distributed as $s=3:1728,\ 7:3456,\ 9:384$. Enumerating every $j$-element deletion/insertion pair for $j=1,2$, testing target membership, verifies per individual vertex the equitable shell-count matrices
$$
 N_1=\begin{pmatrix}15&0&0\\0&18&3\\0&27&6\end{pmatrix},\qquad
 N_2=\begin{pmatrix}90&48&0\\24&139&21\\0&189&27\end{pmatrix}.
$$
Hence edge counts $55,584$ and $478,656$. Exact BFS of $G_1$ gives just two components, $s=3$ and $s\in\{7,9\}$, sizes 1728 and 3840, both complement-invariant. These principal counts reproduce [Ercan 2612.02473v1, Thm 8.1](https://arxiv.org/html/2612.02473v1); the exact shell operators and bridge distribution below sharpen the finite geometry. This is not rediscovery of that manuscript's stronger global claims.

Minimal repair uses
$$
 X=\{1,2,3,7,8,9,13,14,15\},\quad Y=\{1,2,3,5,7,9,11,13,15\}.
$$
Both valid complementary bases; $s(X)=3,s(Y)=7$, replace $\{8,14\}$ by $\{5,11\}$ simultaneously, complement opposite. No distance-one cross-component edge; this distance-two edge connects both components, so $G_1\cup G_2$ connected. The exhaustive exact cross-component distance histogram (each pair chosen once with first endpoint in the $s=3$ component) is

| distance | pairs |
|---:|---:|
|2|82,944|
|3|829,440|
|4|2,405,376|
|5|2,405,376|
|6|829,440|
|7|82,944|

These sum to 6,635,520. Every $s=3$ vertex has 48 minimal bridge neighbors; every $s=7$ has 24, $s=9$ none. Complement symmetry explains symmetry $j\leftrightarrow9-j$. The one-or-two simultaneous exchange graph has 534,240 edges. On the invariant shell-constant subspace its Laplacian is
$$
 \begin{pmatrix}48&-48&0\\-24&48&-24\\0&-216&216\end{pmatrix}
$$
with exact eigenvalues $0,156\pm12\sqrt{53}$, not asserted to be full graph gap. The actual full-quadratic $k=2$ graph is the clique on 5,568 vertices, with gap 5,568 and kernel $e^{-5568t}I+(1-e^{-5568t})J/5568$. Thus a chosen two-label move radius or time normalization is a real structural choice, not fixed by the term "quadratic".

Over any commutative coefficient ring $A$, degree-two multidegree $\mathbf1_E$ monomials $z_X z_{X^c}$ give free module $A^{2784}$. Toric map sends every one to $\prod t_e$; kernel coefficient-sum-zero module of rank 2783. Symmetric-exchange differences span component-sum-zero module of rank $(864-1)+(1920-1)=2782$, by connected-tree telescoping. Quotient is $A$, represented by $z_Xz_{X^c}-z_Yz_{Y^c}$, detected by sum on first component. Adding the one explicit full regrouping repairs **this fiber** over every $A$. Other multidegrees are not thereby solved; Ercan's reported all-degree repair and $2^{64}$ relaxations are credited rather than re-proved.

The independent verifier checks each vertex's two quotient adjacency rows, BFS, actual bridge masks, and exact cross-component histogram by bit counts. Computed counts are finite exhaustive (no floating point).
