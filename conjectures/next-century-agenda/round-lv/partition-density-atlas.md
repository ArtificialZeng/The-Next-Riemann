# Rainbow density, exact sub-Latin counterexample and coefficient-shape obstructions

Let $M$ have rank $r$ on $kr$ labeled occurrences, input basis partition $C$, and output ordered basis partitions $\Omega$. Write $a_C(Q)=N_C(Q)$, $Z_C(X)=\sum_Q a_C(Q)X^Q$ (stationary unnormalized generating polynomial), rainbow fraction $\rho=a_C(J_r)/|\Omega|$ for $k=r$. All counts ordered unless stated.

## 1. Two extremes and direct sums

For uniform $U_{r,kr}$, distribute each source's $r$ labels independently among targets with occupancy counts; target sizes hold by margins. Exact
$$
 a_C(Q)=\prod_{i=1}^k\frac{r!}{\prod_j Q_{ij}!},\qquad |\Omega|=(kr)!/(r!)^k .
$$
For $M=\oplus_{s=1}^r U_{1,k}$ (labeled parallel copies of a coloop matroid), each class assigns its one source element to one output by a permutation; hence $Z_C=\mathrm{per}(X)^r,\ |\Omega|=(k!)^r$. When $k=r$, rainbow condition identifies each class permutation with the symbol positions of a Latin square. Thus
$$
 \rho_{\mathrm{unif}}=(r!)^{2r}/(r^2)!,\quad \rho_{\mathrm{rigid}}=L_r/(r!)^r .
$$
For direct sums of uniform blocks $U_{r_j,kr_j}$, denominator $\prod_j(kr_j)!/(r_j!)^k$; square rainbow count $H\prod_j(r_j!)^r$ where $H$ counts zero-one color matrices whose disjoint sum is $J_r$ and each row/column margin in color $j$ is $r_j$. For each choice, independently permute the $r_j$ source labels to their selected cells; exact no asymptotic.

Build Latin squares row by row, available symbol–column matrix $d$-regular after $r-d$ rows. By van der Waerden permanent lower and Brégman upper there are respectively at least $d^r r!/r^r$, at most $(d!)^{r/d}$ continuations. Multiplying:
$$
 (r!)^{2r}/r^{r^2}\le L_r\le\prod_{d=1}^r(d!)^{r/d}.
$$
Stirling yields $\log\rho_{\mathrm{unif}}=-r^2+O(r\log(r+1))$; for rigid $-r^2-O(r\log(r+1))\le\log\rho\le-r^2+O(r\log^2(r+1))$. The leading exponential scale coincides. **Correction:** the elementary Brégman sum gives the upper $O(r\log^2 r)$ error, not automatically $O(r\log r)$ (since $\sum_d\log(d+1)/d=O(\log^2r)$); stronger asymptotics would need a stronger theorem. See classical Latin enumeration and [1510.06212](https://arxiv.org/abs/1510.06212) for higher Latin analogues.

## 2. Strict sub-Latin density on a genuine sparse paving

**Theorem.** On nine labels $(s,i)\in(\mathbb Z/3)^2$, source row fixes $s$. Bases all triples except nine $F_{ij}=\{(0,i),(1,j),(2,i+j)\}$. Distinct forbidden triples intersect ≤1, so the sparse-paving exchange axiom follows as in contingency-support.md; each source is base. Then $|\Omega|=1176,\ a_C(J_3)=36,\rho=3/98<1/18=L_3/(3!)^3$.

Proof: count unordered partitions then multiply by $3!$. There are $9!/(3!^3 3!)=280$ unrestricted. Each forbidden triple belongs to 10 partitions. Among remaining eight forbidden triples exactly two disjoint from a fixed one (two others per coordinate agreement, disjoint coincidence sets); nine unordered disjoint pairs. Complement of any disjoint pair again forbidden because remaining symbols satisfy $i''+j''$ equal remaining third symbol mod3. Thus three all-forbidden partitions. Inclusion–exclusion $280-90+9-3=196$. Of unrestricted rainbows there are $(3!)^3/3!=36$. Each forbidden triple belongs to $(2!)^3/2!=4$ rainbow partitions, pair and triple contributions also rainbow. Hence $36-36+9-3=6$. Multiply both by 6. Classical $L_3=12$: fix first row, second either cyclic derangement, third forced. Positive rainbow count; only exact Latin-extremizer statement is refuted, not a universal leading exponential lower bound.

A separate non-Fano colored parallel extension in the named atlas has fraction $24/504=1/21<1/18$; so sparse-paving construction not the only family. No general minimum has been characterized.

## 3. Lorentzian and midpoint obstruction

Ordinary Lorentzian polynomial support is M-convex ([Brändén–Huh 1902.03719](https://arxiv.org/abs/1902.03719)). Fixed row **and** column sums allow no unit move $Q-e_{ij}+e_{ab}$ with distinct coordinates, because either row or column sums change. Every nonmonomial full contingency polynomial has at least two support points (source permutations) and fails required unit exchange, regardless of positive coefficient scaling. This holds even for uniform matroid and finite-time kernel once multiple distinct support points appear. It does not refute ordinary one-basis Lorentzian theory; that uses different variables and constraints. The forbidden unit neighbors lie outside the margin slice, not an integer interior support hole.

**Even cycle midpoint logconcavity fails.** Binary vectors encoded 1..7, distinct labels in source rows $C_1=(1,5,6), C_2=(4,2,5), C_3=(4,3,6)$, each independent by distinct nonzero/xor nonzero. Set
$$
 Q_t=\begin{pmatrix}t&3-t&0\\3-t&0&t\\0&t&3-t\end{pmatrix},\quad t=0,1,2,3.
$$
Default destinations of source rows $0,1,2$ are $1,0,2$, alternative $0,2,1$; choose exactly $t$ outgoing labels per row to alternative. At $t=0$ source permutation unique. For $t=1$ record selected outgoing label index per row; for $t=2$ record unselected index. Enumerate 27 triples per parameter; test all target vectors distinct nonzero and xor nonzero. Exactly:
* $t=1$: $(0,0,0),(1,2,1),(2,1,2)$;
* $t=2$: $(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),(1,0,1),(1,0,2),(1,1,1),(1,1,2),(1,2,1),(2,1,2)$.

Therefore counts $1,3,11,\ldots$, since $3^2<11$ raw midpoint fails. Uniform counts $1,27,27$, so density normalization $a_C/a_{\mathrm{unif}}$ fails as well: $(1/9)^2<11/27$. Even simpler rigid rank2 $Q_t=\left(\begin{smallmatrix}2-t&t\\t&2-t\end{smallmatrix}\right)$: counts $(1,2,1)$, uniform $(1,4,1)$, normalized $(1,1/2,1)$, violates normalized midpoint convexity direction for logconcavity. These are exact within-margin comparisons, independent of abstract support issue.

## 4. Fixed rainbow induced graph genuinely disconnected

For odd prime $p$, take $\oplus_{a\in\mathbb F_p}U_{1,p}$ with $k=r=p$; labels $(a,i)$ class $a$, source color $i$. Rainbow basis partition corresponds to Latin square $L(i,j)=a$. Restrict full quadratic moves to preserve rainbow occupancy at every step. On cyclic square $L(i,j)=i+j$, consider regrouping two output columns $j\ne h$. Preserving one source color per output means independently swap the two symbols within a subset $S$ of source rows. Preservation of each class exactly once in each output forces $S+j=S+h$ (the symbols removed from one column must exactly match those arriving). Since $j-h\ne0$ generates additive group of $\mathbb F_p$, $S$ empty or full. Thus nontrivial edges are only entire column swaps, and by the same argument on every column permutation the component contains exactly $p!$ states. A symbol permutation not a translation gives a Latin square outside it, since a column permutation of the cyclic square has $i+\tau(j)$, whereas $\sigma(i+j)=i+\tau(j)$ for all $i,j$ would force $\sigma$ translation. Hence fixed-$J_p$ mixing claim false, even on rank-one direct sums. This does not refute **unrestricted** marked heat kernel which may leave the slice.

## 5. Same graph, distinct occupancy mass

Rank-three direct sum of rank-two matroid with parallel classes $A=\{a,a'\},B=\{b,b'\},C=\{c\},D=\{d\}$ and rank-one class $X=\{x,x',x''\}$, ground9, k3. Unmarked state count $6\times60=360$. Two color schemes from legitimate source bases:
$$
 (abx,a'b'x',cdx''),\quad (abx,a'cx',b'dx'').
$$
For fixed permutation of three X symbols to outputs, each color sends its other two labels to the remaining two outputs, eight assignments. In first coloring only one conflict (double A or B at output holding third X), so four assignments survive. In second AB/AC/BD: one placement of first A activates both parallel conflicts, yielding one, the other none, yielding four. Thus exact rainbow counts 24 vs30. All unmarked kernel/operator invariants of this **same graph** identical, yet stationary marked fractions differ. This gives a model-level anti-forgetting statement, not literal logical independence of open conjectures.

## 6. Further exact colored atlas

Distinct-label source choices in verify_density.py (different from greedy choices in verify_named.py):
* K4 tree rows edges (01,02,03)|(01,12,13)|(02,12,23);
* Fano (1,2,4)|(3,5,7)|(6,1,2); non-Fano relax line {3,5,6} then same parallel extension (valid sparse paving);
* Vámos rank4 as five forbidden unions of rank-two legs except final pair of legs, alternating rows (0,2,4,6)|(1,3,5,7) twice;
* binary spike rank4 each pair $e_i,e_i+\mathbf1$ with these same alternating input rows;
* rank4 additive sparse paving on four rows of four labels, forbid all 64 transversal 4-sets whose symbols sum 0 mod4 (pairwise intersection ≤2, true matroid).

Exact recursion on remaining label mask $S$: $F(\emptyset)=1,\ F(S)=\sum_{B\subset S,\min S\in B}F(S\setminus B)$. Restrict allowed bases to rainbow masks for numerator; multiply by $r!$. Unique block containing smallest element proves nonredundant enumeration.

| instance | bases | N | N(J) | density |
|---|---:|---:|---:|---|
|K4|49|288|24|1/12|
|Fano|56|480|48|1/10|
|non-Fano|57|504|48|2/21|
|binary midpoint|50|384|24|1/16|
|sparse paving3|75|1176|36|3/98|
|Vámos doubled|1040|8724480|27840|29/9088|
|spike doubled|896|4945920|25920|27/5152|
|additive paving4|1756|54738648|110592|1536/760259|

All 10/465 column-permutation classes of square margins (55/10147 ordered matrices) are nonempty in these selected rank3/4 examples. Thus neither this nor broader contingency scan finds an **unrefined** interior zero. Prescribing an extra rainbow basis itself can force exact failure (see contingency-support); that is a different mark. We do not overclaim universality of supports, counts, or polynomial gap.
