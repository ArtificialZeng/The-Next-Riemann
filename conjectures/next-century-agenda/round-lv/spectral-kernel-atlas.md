# Full-quadratic spectral atlas: exact gaps, marked kernels, and hidden slow modes

## 1. Pair projections, clocks, and universal overlap law

For labeled partition state $D$, let $b_{ij}(D)$ be the number of ways to redivide the union of rows $i,j$ into ordered bases, including original. Constant on each corresponding clique. Let $E_{ij}$ average uniformly there; it is an orthogonal projection in uniform state $L^2$. Distinct row-pair edges never coincide. Thus simple Laplacian and pair bath are
$$
 L=\sum_{i<j} b_{ij}(I-E_{ij}),\quad H=\sum_{i<j}(I-E_{ij}),\quad b_{\min}H\preceq L\preceq b_{\max}H .
$$
The products use multiplication by $b_{ij}$, which commutes with the corresponding projection. Pair bath with total rate one has generator $H/\binom k2$. Raw heat $e^{-tL}$ is uniform-stationary in its component, unlike degree-stationary edge walk. The counterexample exponential-rate-bottleneck.md makes this distinction sharp.

For any label $e$, $E_{ij}\mathbf1_{e\in D_i}=(\mathbf1_{e\in D_i}+\mathbf1_{e\in D_j})/2$ by whole-row swap involution, without connectivity. Hence every centered mark $A_C(D)_{ab}-r/k$ is a bath eigenfunction of $H$ at $k/2$. Starting at $C$ the exact expectation is
$$
 E_C A_{ab}(D_t)=r/k+(r\delta_{ab}-r/k)e^{-kt/2}
$$
in pair-rate-one clock per pair, or exponent $t/(k-1)$ in total-rate-one clock. If start arbitrary $B$ replace $r\delta_{ab}$ by $A_C(B)_{ab}$. It holds on disconnected components as well. Thus marginal first moment mixing cannot certify White connectivity. For raw graph, sum of row-swap Laplacians $L_s=\sum_{i<j}(I-R_{ij})\preceq L$; they commute because $L$ equivariant under every row permutation. Centered marks lie in $L_s$-eigenspace $k$ by direct swap counting; hence uniform norm under raw heat at most $e^{-kt}$ times original on that eigenspace, again without connectivity. Each component is row-permutation invariant and has mean mark $r/k$.

## 2. Exact gap on uniform and products of uniform factors

For $U_{r,kr}$, pair clique size $b=\binom{2r}r$. Graph regular degree $\binom{k}{2}(b-1)$. We prove
$$
 \lambda_1(H)=k/2,\quad \lambda_1(L)=bk/2,\quad
 \lambda_{\rm norm}=\frac{b}{(k-1)(b-1)}.
$$
Lazy edge normalization halves the last number.

For $k=2$ bath projection onto constant, gap 1, immediate. For $k\ge3$, condition on fixed row $i$; induction for remaining $k-1$ rows implies their internal energy $\ge(k-1)\|f-P_i f\|^2/2$, $P_i$ conditional expectation on fixed row. Summing over $i$ counts each pair $k-2$ times. For meanzero $f$, bound $\|\sum_iP_i\|\le k/(k-1)$ as follows. Each row uniformly an $r$-subset of $kr$ elements. Embed centered row functions by isometries $T_i$; Gram $T^*T$ has identity diagonals and disjointness-averaging off-diagonals $K$. On the span $V_s$ of indicator functions $\mathbf1_{A\subset B}$, $|A|=s$, these spans nested; $K$ maps such an indicator to $\binom{kr-r-s}{r-s}/\binom{kr-r}r$ times $\mathbf1_{A\cap B=\emptyset}$. Inclusion-exclusion and self-adjointness give eigenvalues on $V_s\ominus V_{s-1}$ equal
$$
 \kappa_s=(-1)^s(r)_s/((k-1)r)_s .
$$
All nontrivial negative eigenvalues magnitude ≤$1/(k-1)$, positive ≤$1/(k-1)^2$. Gram row-direction eigenvalues $1-\kappa,1+(k-1)\kappa$ therefore bounded by $k/(k-1)$. Since $TT^*=\sum P_i$ shares nonzero spectrum, the bound follows. Thus
$$
 (k-2)\langle f,Hf\rangle\ge (k-1)(k-k/(k-1))\|f\|^2/2,
$$
proving gap at least $k/2$; exact upper from label mark eigenfunctions. This also proves connectivity rather than presuming it.

For direct sums of uniform factors $U_{r_j,kr_j}$, $b=\prod_j\binom{2r_j}{r_j}$, induction on row conditioning unchanged. One-row $K$ is tensor product of disjointness operators of the factors. Nontrivial eigenproducts obey same magnitude bounds (a positive one either has one positive nonconstant factor or at least two negative ones). Hence all three gap formulas persist, including partition-coloop models. Uniform overlap itself is Markov with exact hypergeometric redivision: conditional pair column total by color $m_a$, new row occupancy $u_a$ has weight $\prod_a\binom{m_a}{u_a}/b$ with $\sum u=r$. In products one must retain separate factor overlap matrices; summed mark generally not closed.

## 3. Exact small spectra and mark nonlumpability

All examples use $k=3$. Independent graph enumeration and Newton characteristic-polynomial certificates in verify_graph_spectrum.py give:

| matroid | vertices | raw degree | complete raw Laplacian spectrum (multiplicities in parentheses) |
|---|---:|---|---|
| $U_{2,6}$ |90|15|0(1),9(10),10(9),13(18),18(52)|
| rank2 parallel classes 2,2,2 |48|9|0(1),4(3),6(10),8(9),10(6),12(19)|
| rank2 classes 2,2,1,1 |60|11(48),13(12)|characteristic factors below|

For 2211, polynomial is
$$
 x(x-16)^2(x-14)^{19}(x-12)^4(x-10)^7(x-8)^4(x-7)^2(x-6)^3
 (x^2-25x+146)^2(x^2-22x+104)(x^3-33x^2+344x-1116)^4.
$$
Gap exactly 6: quadratic roots >6 (smaller roots from rational discriminants), cubic at $x=6-y,y\ge0$ equals $-(y^3+15y^2+56y+24)<0$. In 222 marks decay at raw rate 6 while full gap4. In uniform gap9 matches general theorem. Finite time exact kernel for the integer-spectrum cases via spectral projector $E_a=\prod_{b\ne a}(L-bI)/(a-b)$ on distinct eigenvalues and $P_t=\sum_a e^{-at}E_a$; insert sum over occupancy class to compute any marked coefficient. This is an exact polynomial-exponential formula rather than numerical matrix exponentiation.

Counterexample to closure of the $Q$-process: class labels of six elements $0,0,1,1,2,2$, color tuple $C=((0,2),(1,4),(3,5))$, states $D=((0,5),(1,2),(3,4)), E=((0,3),(2,4),(1,5))$, elements numbered 0–5. Both have flattened $Q=(1,1,0,0,1,1,1,0,1)$ but counts of outgoing neighbors with $Q'=(1,1,0,0,0,2,1,1,0)$ are 0 vs 1. Enumeration verifies exact neighbors. Hence derivative at zero of marked heat coefficient differs, so occupancy alone is not a Markov lump or sufficient transport state. Same unmarked graph can also support distinct marked density by color changes (density manuscript).

## 4. Graphic, Fano and rank-four spectral certificates

For any $k=3$ carrier, $H=3I-\sum_iP_i$ where $P_i$ fixes row $i$. Row law proportional to $b(A)$ number of compatible ordered splits in remaining rows. For admitted bases $A,B$, one-row reversible matrix $K(A,B)=1/b(A)$ when disjoint with remaining third row base, else zero. Same Gram decomposition yields
$$
 \lambda_1(H)=3-\max(1-\kappa_{\min},1+2\kappa_{\max})
$$
when right side positive, with nonconstant row eigenvalues. The certificate works in the smaller row basis space, not full raw graph.

| carrier (binary column integers, occurrences distinct) | vertices | degrees | row-clique size distribution | exact nonzero lower bound for raw gap |
|---|---:|---|---|---|
| graphic K4 + repeated star [3,5,9,6,10,12,3,5,9] |384|21(96),25(288)|8(36),12(8)|$4(3-\sqrt3)$|
| Fano [1,2,3,4,5,6,7,1,2] |480|25(384),29(96)|8(36),12(16)|8|
| graphic example direct sum rank1 3 repetitions of new independent 16 |2304|45(576),53(1728)|16(108),24(24)|$8(3-\sqrt3)$|

Graphic incidence columns use four vertex bits; rank3 correct. For first row matrix, char polynomial of $24K$ factors
$$
 x^8(x-24)(x+12)^8(x-6)^{10}(x+6)^3(x^2-24)^3(x^2-12x-72)(x^2-6x-24)^3 .
$$
Extrema on nonconstant row modes $-1/2,(1+\sqrt3)/4$ as roots divided by 24. Fano:
$$
 x^{19}(x-24)(x-12)^3(x+12)^8(x-8)^2(x-4)^2(x+4)(x^2-72)^3(x^2-48)^2(x^2-8x-24)(x^2-4x-24)^2 .
$$
Nonconstant extrema ±1/2. These yield exact bath gaps $ (3-\sqrt3)/2,1$, then raw lower bound via $b_{\min}H\preceq L$. Rank4 tensor row matrix has same extrema (new rank1 factor eigenvalues −1/2,1), hence displayed larger lower bound. These are rigorous **bounds, not computed entire raw spectra** for larger graphs. Positive bath gap proves connectivity.

Exact certificate algorithm for integer matrices $L$ or $24K$: compute traces of powers by applying sparse rows to each coordinate vector, compare monic product coefficients $c_j$ with Newton identities $jc_j+\sum_{h=1}^j c_{j-h}\operatorname{tr}(A^h)=0$. Uniqueness gives exact characteristic polynomial. No floating eigenvalue inference. Non-Fano support/counts separately in verify_named; general finite-time formula below applies regardless.

## 5. Finite-time and conductance bounds

For every full graph, including degenerate/irregular, $\Delta\ge\max\deg$ gives exact uniformization
$$
 e^{-tL}=e^{-\Delta t}\sum_{m\ge0}(\Delta t)^m(I-L/\Delta)^m/m! .
$$
Powers are rational and truncation entrywise error at most the explicit Poisson-series tail (or same for marked sums since stochastic rows). In connected fiber gap $g$ implies total variation ≤$\frac12\sqrt{N-1}e^{-gt}$ from spectral theorem and Cauchy–Schwarz. This supports exact kernel evaluations and explicit times, not numerical hidden assumptions. For clique $K_N$, normalized Cheeger conductance minimum is $(N-\lfloor N/2\rfloor)/(N-1)$ by cut size $s(N-s)$ and volume $s(N-1)$; for other examples we report cuts/gap bounds rather than claiming exact Cheeger minimizers. General connected graph diameter $D$ yields $\lambda_1(L)\ge4/(ND)$ by Popoviciu variance bound $N\,\mathrm{range}^2/4$ and a shortest path between extrema. The exponential normalized bottleneck in the separate manuscript is not contradicted by these raw bounds.

No universal polynomial pair-bath gap is proved. Calibration and path-operator comparisons are not a resolution of residual White or Rota.
