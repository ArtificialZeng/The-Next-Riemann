# Contingency support: exact positive sectors and explicit refined-mark holes

All inputs are labeled occurrence matroids as in labeled-transport.md. Let $C_i$ be disjoint input bases, $N_C(Q)$ count ordered output partitions with occupancy $Q$ of integer margins $r$. The full all-$Q$ statement is not proved, and no unrefined integer zero is claimed from the scans.

## 1. Two-row exact support and sharp cycle counts

For $k=2$ every $Q$ has diagonal $r-m$, off-diagonal $m$, $0\le m\le r$. Fix any $m$-subset $X\subset C_1$, $P=C_1\setminus X$. On $E=C_2$ define rank-$m$ matroids $N_1=(M/P)|E,\ N_2=((M/X)|E)^*$. For $S\subset E$, their rank-sum expression in the common-base min–max theorem is
$$
 r_1(S)+r_2(E\setminus S)=r_M(P\cup S)-(r-m)+r_M(X\cup S)-|S|\ge m .
$$
The inequality is submodularity with union $C_1\cup S$ of rank $r$ and intersection $S$ independent. By matroid intersection there is a common base $Y\subset C_2$ size $m$; $P\cup Y,\ X\cup(C_2\setminus Y)$ are bases. This is the classical Greene–Woodall multiple symmetric exchange property, not serial exchange connectivity. Each prescribed $X$ yields a distinct output, hence $N_C(Q)\ge\binom rm$; upper $\binom rm^2$ by unconstrained choices. The full quadratic graph is clique on $N$ states. Exact time kernel for any $Q$:
$$
 K_t(B,C;Q)=e^{-Nt}\mathbf1_{\{A_C(B)=Q\}}+(1-e^{-Nt})N_C(Q)/N.
$$

**Cycle-supported contingencies, all matroids.** If the bipartite support graph of $Q$ has maximum degree at most two, components are isolated edges and even cycles. On a cycle relabel rows/columns to have only $Q_{ii}=r-m,\ Q_{i,i+1}=m$ (margins force constant $m$). [Lasoń's multiple cyclic exchange theorem, 1605.09749 Thm 1](https://arxiv.org/pdf/1605.09749) proves precisely that a prescribed outgoing $X_1\subset C_1$, size $m$, can be cyclically replaced by some outgoing equal-size $X_i\subset C_i$ preserving all output bases. Brief derivation of its proof: give $C_1\setminus X_1$ color list $\{1\}$, $X_1$ list $\{2\}$; elements in other rows $i$ have lists $\{i,i+1\}$ cyclically. For any subset $S$, sum ranks over allowable color sets restricted to $S$ is at least $|S|$: merge the first and last allowable sets by submodularity, peeling the independent intersection $S\cap C_k$, then merge backwards through successive rows, peeling $S\cap C_{k-1},\ldots,S\cap C_2$, and finally join $S\cap X_1$ and $S\cap(C_1\setminus X_1)$ inside $S\cap C_1$. The rank sum is at least the sum of ranks on the original row intersections (all independent). Matroid union therefore colors the whole ground set by independent sets with these lists, each necessarily of size $r$. Equal outgoing size follows by cardinality at each vertex. The argument treats labeled occurrences, so disjointness holds. This yields the sharp lower bound product of $\binom rm$ over support cycles by arbitrary $X_1$, isolated edges factor 1. Sharpness on $r$ parallel classes of size $k$: each class on a cycle either stays in all rows or circulates in all, exactly $\binom rm$ choices. In particular rank two has all-$Q$ support since its margins force support degree at most 2.

Representable refinement: on a cycle of bases $C_i$ represented by invertible basis matrices $B_i$, put $T_i=B_i^{-1}B_{i-1}$. With outgoing index sets $X_i$ of size $m$, the basis condition is $\det T_i[X_i,X_{i-1}]\ne0$. Exterior powers $W_i=\wedge^m T_i$ multiply in cyclic-composition order to identity, so for each prescribed $X_1$ the corresponding diagonal entry is a signed sum (in the coefficient field) equal to 1. At least one product of nonzero minors exists. This algebraic circulation identity is a refinement of the existing all-matroid existence theorem.

## 2. All Q on transversals and common-flat flags

For a transversal matroid presented by $r$ slots, assign each input basis a perfect matching onto the $r$ slots. Decompose the $r$-regular bipartite multigraph of $Q$ into $r$ perfect matchings by Hall, label by slots. Send the uniquely slot-matched element in each row along the corresponding matching edge; each target receives one element per slot, so is a base. Distinct ordered lists of slot permutations produce distinct labeled partitions. Hence
$$
 N_C(Q)\ge [X^Q]\,\mathrm{per}(X)^r .
$$
For $r$ parallel classes of size $k$ equality holds, because each class must choose exactly a permutation of source labels to targets. For direct sums of all-Q-support components, split $Q$ by grouping its $r$ permutation matrices into groups of component ranks, solve independently and union bases. 

More generally let all input bases meet fixed flat flag $F_0\subset\cdots\subset F_m=E$ in bases of the flats (take $F_0$ rank zero). Their differences are bases of successive restrictions/contractions $M|F_\ell/F_{\ell-1}$. Group the permutation matrices according to the rank increments. If every quotient has all-Q support, solve each, then union the target pieces; induction in the flag and contraction-basis lifting proves each union a base. In particular all increments ≤2 or transversal quotients work. This is an exact arbitrary-contingency statement for these typed classes, not a generic Rota proof.

## 3. All-Q finite searches and named exact atlas

For each instance generate **every** contingency matrix modulo output-column permutation: enumerate all nonnegative length-$k$ rows summing to $r$, subtract remaining column capacities recursively, retain sorted columns. Column permutation preserves realizability via output row permutation; so checking these canonical classes is exhaustive for the fixed input coloring. Generate all labeled $r$-subsets, keep actual bases (binary elimination, incidence-vector graphic rank, mod-3 non-Fano, sparse-paving exclusion or slot matching), group masks by their input occupancy vectors. For each $Q$, choose disjoint masks of its required column types, exhausting the possible assignments. Size $kr$ means disjoint union automatically covers the ground. No assertion of realizability from mere individual feasible columns.

The verifier includes 62,193 class checks in 4 deterministic exhaustive/seeded families (rank two up to five rows, binary rank three with first fixed standard basis and all ordered choices of two row bases, further seeded binary rank3/4, and seeded sparse paving rank3/4). Sparse-paving construction excludes $r$-sets with pairwise intersections ≤$r-2$ and keeps all source rows. Matroid exchange: for fixed $x\in B\setminus B'$, the candidates $B-x+y$, $y\in B'\setminus B$, meet in $r-1$ positions, so at most one forbidden; if only one it is $B'$. Thus these are genuine matroids. All checks pass; seeded instances do not exhaust all matroids.

A second named deterministic atlas (verify_named.py) forms source bases by maximizing uncovered underlying labels greedily, lex tie break, and adds repeated occurrences in parallel where needed; all-Q checks include uniform, parallel-coloop, graphic $K_4,K_5$, Fano/Fano representation lifted to $\mathbb F_3$ for non-Fano, Vámos, binary spike $I|(\mathbf1-I)$ over GF(2), transversal and sparse paving. Explicit ranks and source selections in the verifier. Counts of ordered total/rainbow states use exact subset partition recursion, requiring the minimum remaining element belong to next chosen base and multiplying by $k!$. Representative rainbow-slice results:

| family | r=k | ordered N | rainbow N(J) | density |
|---|---:|---:|---:|---:|
| graphic K4 repeated star-type labels |3|216|12|1/18|
| graphic K5 |4|331776|576|1/576|
| Fano |3|480|48|1/10|
| non-Fano |3|504|24|1/21|
| Vámos |4|2509056|8064|8064/2509056|
| binary spike4 |4|1638144|5184|5184/1638144|
| transversal3 |3|1332|216|6/37|
| sparse paving3 |3|1176|36|3/98|

Both non-Fano and sparse paving are below rank-three rigid Latin density $1/18$. We tested ranks 2,3,4 and row counts 2,3 and up to 4 as typed, not universal arbitrary ranks. The original all-Q question remains open after these calibrations. In particular the search does **not** establish existence of all exact Rota rainbow decompositions.

## 4. Genuine stronger-mark zero holes, not an original all-Q counterexample

Known Chow/common-base packing obstruction, graphic $K_4$: mark its edges by the three opposite pairs $\{12,34\},\{13,24\},\{14,23\}$. Of eight transversals one each, four are spanning-tree stars, four triangles; complement of a star a triangle. Thus two rainbow spanning trees individually feasible but impossible as a partition, even though ordinary two-basis decomposition exists (Hamilton path and complement). Fractional average of four stars gives $\frac12\mathbf1_E$, and using stars once each packs two copies. See [Harvey–Király–Lau](https://www.math.uwaterloo.ca/~harvey/Publications/Chow/Chow.pdf). These opposite pairs are not full rank-three source bases, so zero fiber is for **extra arbitrary marks**, not the typed original Q.

Even with actual source bases, extra prescribed column marks can obstruct completion. Binary rank-three input $C_1=(e_1,e_2,e_3),C_2=(e_1,e_2+e_3,e_1+e_2),C_3=(e_1,e_2,e_3)$ with distinct copies. Prescribe first rainbow output $(e_3\text{ from }C_1,e_1+e_2\text{ from }C_2,e_2\text{ from }C_3)$. It is independent (three vectors span), but leaves three parallel copies of $e_1$ for two remaining bases, impossible. Thus a refined marked completion coefficient vanishes even for one legal partial rainbow base. This does not assert $N_C(J_3)=0$; full Rota remains viable.
