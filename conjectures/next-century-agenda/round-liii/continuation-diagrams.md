# Coherent continuation diagrams and the exact common-window interleaving gap

All claims in this manuscript are algebraic over a field $\mathbb F$; no realization by Hamiltonians or genuine Floer continuation is assumed. A finite filtered chain complex has increasing filtration $F^a C$ with differential filtration-nonincreasing. A map of shift $\delta$ sends $F^a$ to $F^{a+\delta}$; a filtered homotopy of shift $\delta$ obeys the same on its degree-one map.

Fix $L>0$ and $C=\mathbb F h\oplus E^{\oplus m}$, with $h,u_j$ in degree zero, $v_j$ in degree one, $\partial v_j=u_j$, $\partial h=\partial u_j=0$; filtration $h,u_j=0,\ v_j=L$. Thus $H_0(F^aC)=0$ for $a<0$, $\mathbb F h\oplus\mathbb F^m$ for $0\le a<L$, and $\mathbb F h$ for $a\ge L$; all other persistence homology vanishes. Ordinary barcode is one infinite $[0,\infty)$ and $m$ finite $[0,L)$. One may freely append a fixed graded permanent summand with endpoint gap $g$ to represent formal spectral selectors; neither the vertex barcode nor that gap nor boundary depth $L$ changes across the examples.

Every linear endomorphism $A$ of $\mathbb F^m$ lifts to a chain map $F_A$ acting by $A$ simultaneously on the $u$- and $v$-vectors and by identity on $h$. It has shift zero, commutes with the differential, and $F_{BA}=F_BF_A,\ F_I=id$. Each $F_A$ is unfiltered chain homotopic to identity: $h_A(u)=(A-I)v,\ h_A(v)=h_A(h)=0$ gives
$\partial h_A+h_A\partial=F_A-id$.
This homotopy has shift $L$. It cannot have smaller shift if $A\ne I$, since for some degree-zero $u$ the nonzero difference must be boundary of an element of $\operatorname{span}(v_j)$ at filtration $L$. The homotopy cost is thus exactly $L$, even though the arrows have shift zero and act by identity on total homology.

## 1. Sharp multi-arrow rank interval

**Theorem.** For $k$ arrows all on the above $C$, with transient ranks $r_i$, the rank $t$ of the long transient composite lies in
$$
 \max(0,\sum_i r_i-(k-1)m)\le t\le\min_i r_i.
$$
Every integer in this interval is attained.

The upper bound is immediate; the lower follows from successive Sylvester rank inequalities $\operatorname{rank}(BA)\ge\operatorname{rank} B+\operatorname{rank} A-m$. For sharpness, put $c_i=m-r_i,\ u=m-t$. The interval conditions are precisely $\max_i c_i\le u\le\sum_i c_i$. If $u=0$ choose all deletion sets empty. Otherwise on a cyclic universe of $u$ points take successive cyclic blocks of lengths $c_i$, starting at cumulative lengths modulo $u$. Each block consists of distinct points and their union covers the universe. The $m-u$ remaining coordinates are untouched. Take $A_i$ the coordinate projections deleting these sets. The composite transient rank is exactly $t$; full rank at $0\le a<L$ is $1+t$, all total homology maps identity.

## 2. Arbitrary consecutive-arity separation

For $m\ge2$ consider $m$ arrows on $m+1$ copies of $C$. Diagram A deletes coordinate $j$ at arrow $j=1,\ldots,m$. Diagram B deletes $j$ for $j<m$, and 1 at arrow $m$. Define every long arrow by composition, exactly functorial. Every **proper consecutive subpath** sees distinct deletions in both diagrams. A single permutation of the transient basis labels carries the ordered deletions in A to B; apply it simultaneously to $u_i,v_i$ at every vertex and fix $h$. This is a filtered chain isomorphism intertwining the subdiagram including long maps. Thus all vertex barcodes, individual arrow diagrams and filtered mapping cones, every proper consecutive subdiagram and all total homology maps agree.

But on every filtration $0\le a<L$, full composite transient ranks are zero and one respectively. Full degree-zero ranks are 1 and 2. The full diagrams cannot be isomorphic. No indistinguishability claim is made for arbitrary subsets retaining the full long arrow.

## 3. Exactly marked interleaving distance

A vertex persistence module is the ordinary one-parameter functor $a\mapsto H_*(F^aC)$. For a fixed finite path category $D$, a persistence diagram is a functor $D\times\mathbb R\to\mathrm{Vect}$. A $\delta$-interleaving is a pair of natural transformations shifted by $\delta$ in the real variable satisfying usual $2\delta$ composite equations and naturality in **all** arrows of $D$.

For $\delta<L/2$, apply the transformations at $a=0$: each vertex map is injective since its composite with the reverse equals the identity shift $0\to 2\delta$. Equal dimension $m+1$ forces isomorphisms; naturality in $D$ then intertwines full composite ranks, impossible. Conversely at $\delta=L/2$, take identity on $h$ whenever present and zero on the transient sectors in both directions. They commute with every arrow and persistence structure map; the $2\delta$ shift kills every finite interval and preserves $h$, so the interleaving equations hold exactly. Therefore
$$
 d_I^D(A,B)=L/2
$$
even though every vertex and every proper consecutive subdiagram has ordinary (or corresponding restricted marked) distance zero. More generally for pairwise equal vertex transient dimensions and identical persistent blocks, with all maps block-diagonal preserving the two parts and transients on the common window $[0,L)$, the marked distance is zero iff transient representations are isomorphic and $L/2$ otherwise: short interleavings must preserve the transient subspace, the kernel of late structure maps, and give an isomorphism; the long interleaving forgets it entirely.

This does NOT contradict the classical isometry for finite constructible one-parameter persistence over a field, $d_I=d_B$. A single finite interval vs zero has both distances $L/2$; chain contraction cost $L$ is a different quantity. Ordinary barcodes classify individual persistence modules, not an additional arrow category. See [Lesnick 1106.5305](https://arxiv.org/abs/1106.5305), [Chazal et al. 1207.3674](https://arxiv.org/abs/1207.3674), [Usher–Zhang 1502.07928](https://arxiv.org/abs/1502.07928) (filtered Floer–Novikov chain classification, different setting).

## 4. Positive survival theorem: control the return homotopy

Let $f:C\to D$ have shift $a\ge0$, $g:D\to C$ shift $b\ge0$, and $gf-id=\partial h+h\partial$ where $h$ has shift $c\ge0$. Put $T=\max(a+b,c)$. At filtration $s$, include both sides into $F^{s+T}C$. They become chain homotopic inside this filtered target, so the structure map in homology $H(F^sC)\to H(F^{s+T}C)$ factors through $f_s:H(F^sC)\to H(F^{s+a}D)$ and then $g$ followed by inclusion. In particular
$$
 \operatorname{rank} f_s\ge\operatorname{rank}[H(F^sC)\to H(F^{s+T}C)].
$$
Every class surviving this structure shift is not killed by $f_s$. The symmetric estimate gives the usual controlled interleaving when both return homotopies fit the summed shifts. In the deletion example the return homotopy costs exactly $L$, so this lower bound permits all transients to vanish. A purported Floer transport law must control these homotopies analytically; zero forward shift and invariance of total homology alone are insufficient. We have not shown that geometric Floer continuation realizes the arbitrary deletion diagrams.

The standard-library code tests rank attainability, all proper consecutive isomorphism witnesses, matrix homotopy identities over several finite fields, and exact shift thresholds.

## 5. Realization by monotone sublevel CW inclusions

The separation persists with actual topology and *identity* chain maps, not merely abstract projections. Take a fixed star tree with root $h$ and $2m$ leaves, edges from root to leaves. In the cellular chain basis $u_j=\mathrm{leaf}_j-h$ and edge $v_j$, $\partial v_j=u_j$. Root action is zero. Initially $m$ original leaves are active (vertex action 0, edge action $L$); $m$ future leaves have both actions $L$. In each of $m$ steps retire one active leaf by lowering its edge action to 0, and activate a future leaf by lowering its vertex action to 0. All cell actions are monotone nonincreasing and the arrows are literal inclusions of sublevel CW complexes, with identity map on the underlying tree.

Diagram A retires original leaf $i$ at step $i$. Diagram B retires original leaf $i$ for $i<m$, then retires the first newly activated leaf instead of original leaf $m$. At stage $i$, both diagrams have exactly $i$ retired zero-length pairs at zero, $m$ active pairs with interval $[0,L)$, and $m-i$ future zero-length pairs at $L$. Every proper consecutive subpath ending before the final transition is identical; one containing the final transition must start after the first transition if proper. Every retired leaf in that subpath was already active at its start, in both diagrams. Match their retirement order by a permutation of the starting active leaves, match future activations and the unchanged leaves, and extend to the retired category. The single permutation intertwines all cell filtrations and arrows of that entire proper subpath.

The long low-action homology composite has rank one in A, two in B, because one original leaf survives in B. The common-window marked interleaving proof applies unchanged to their degree-zero persistence diagrams, giving distance $L/2$. Thus the multi-arrow separation can hold despite literal monotone inclusions and fixed total topology. This is a topological realization, not a claim that these filtrations are Hamiltonian Floer complexes.

The same construction can be made with **all finite bars positive**, avoiding tied intra-pair endpoints: root at $-2L$, retired vertex/edge levels $(-L,-L/2)$, active $(0,L)$, future $(3L/2,2L)$. At retirement and activation lower both endpoints of the relevant category. All literal sublevel inclusions and history permutation arguments survive, all bar lengths at most $L$. At times $0\le a<L$ there are exactly the root and $m$ active bars, so the lower interleaving bound is unchanged. At $L/2$ the zero-transient interleaving still works. Blowing up each leaf into $2^j$ copies gives a sequence at fixed number of arrows with identical marginal exponential bar-count growth $\log2$, but longest transient image exponential rates $0,\log2$ (use $\log(1+\mathrm{rank})/j$). These are sequences of filtered diagrams, not iterates of an actual Hamiltonian map.
