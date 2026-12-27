# Unconditional grounding, sharp bounds and anti-collapse tests

We use classical Hasse–Weil for smooth projective curves, not any current conjecture about complexity. The underlying point-count argument is proved in architecture.md. Every calibration below concerns the *actual geometric source*, or is explicitly labeled a countermodel.

## 1. Uniform Weil-to-Walsh theorem

For a distinct simple-pole configuration and nonempty $S$ of size $h$,
$$
 |\widehat\mu_A(S)|\le \frac{2(h-1)\sqrt q+(N-h)}{Q}.
 \tag{1}
$$
Indeed, $H^1(C_S)$ has dimension $2(h-1)$ with Frobenius eigenvalues of absolute value $\sqrt q$, while the $N-h$ boundary lines have eigenvalues $\pm1$. This conclusion also follows directly from $|\#C_S(K)-(q+1)|\le2(h-1)\sqrt q$ and deleting the additional punctures. In particular
$$
 B_{q,N}:=\max_{S\ne\varnothing}|\widehat\mu_A(S)|
 \le \frac{2(N-1)\sqrt q}{q+1-N}
$$
for $N\ge2$; for $N=1$ every output bit is exactly uniform. (The displayed upper bound holds also for $N=1$.)

Equation (1) is the classical individual-character regime of the architecture. For every real observation $h$ we derive the unconditional observation bound
$$
 |\langle\sigma_A,h\rangle|\le
 B_{q,N}\sum_{S\ne\varnothing}|\widehat h(S)|.
 \tag{2}
$$
No dimension blowup is hidden: the Fourier sum can have $2^N$ terms, and it is **not** polynomially bounded for arbitrary small circuits. If $N\le2^{\sqrt d}$, then $B_{q,N}\le 2^{-\frac12d+\sqrt d+O(1)}$. For any marginal with $k$ coordinates, by Parseval/Cauchy–Schwarz its total variation distance from uniform is $\le\frac12 B_{q,N}\sqrt{2^k-1}$. This controls all experiments in $k\le d/2$ coordinates even when the full source has an exponentially sparse support. In contrast, the full $N$-bit total variation distance is at least $1-(q+1)2^{-N}$.

**Corollary (seed entropy does not silently collapse).** The collision probability is
$$
 \sum_y\mu_A(y)^2
   =2^{-N}\sum_{S\subseteq[N]}|\widehat\mu_A(S)|^2
   \le 2^{-N}+B_{q,N}^2(1-2^{-N}).
$$
Since $(\sum_y\mu_A(y))^2\le |\mathrm{supp}(\mu_A)|\sum_y\mu_A(y)^2$, this gives a quantitative lower bound on the actual range size. If $2d\le N\le2^{\sqrt d}$, then for large $d$, $B_{q,N}\le 4N/\sqrt q$, and $|\mathrm{supp}(\mu_A)|\ge q/(17N^2)$. The order-two Rényi entropy in bits is at least $d-2\log_2N-\log_2 17$, versus the uniform seed entropy $d+o(1)$. Hence uniformly over the marked configurations in the long-output regime, the source cannot collapse into an exponentially smaller effective seed on the $d$-scale. This is a genuine unconditional property of the entire support, not a proof of circuit hardness.

**Exact nondegenerate model with two separate simple poles.** Over $\mathbb F_4=\mathbb F_2[t]/(t^2+t+1)$, take poles $0,\infty$, $f_1=1/x, f_2=x$ on $\mathbb F_4^\times$. The three output bit pairs are $(0,0),(1,1),(1,1)$. Hence the one-bit means are both $-1/3$, the two-bit parity mean is 1, and the genus-one curve $y^2+y=x+1/x$ has $\#C(\mathbb F_4)=8$ (trace $-3$). The diagonal measure is not independent uniform. This exactly illustrates the need to grow the field relative to the observation; it is not a counterexample to CFDA, which is asymptotic. The same calculation in $\mathbb F_8$ gives counts $(0,3,3,1)$ in binary lexicographic order and parity mean $-5/7$, equivalently genus-one Frobenius trace $+5$. These genuinely nonzero joint moments are recorded in the verification output. The code checks all character moments against actual fiber counts on several field/pole configurations, also with a pole at infinity.

## 2. First large-output positive model: arbitrary parity decision trees

A parity decision tree of depth $t$ adaptively queries arbitrary subset parities of the entire $N$-bit string, then outputs 0 or 1. It is not restricted to bounded-coordinate tests, and its individual queried parities may be dense. Each accepting leaf indicator is a product of at most $t$ factors $(1\pm\chi_S)/2$; the Fourier $\ell^1$ norm of each factor is at most 1 (if $S=\varnothing$, the factor is 0 or 1). The coefficient convolution identity $\widehat{uv}(S)=\sum_T\widehat u(T)\widehat v(S\triangle T)$ gives $\|\widehat{uv}\|_1\le\|\widehat u\|_1\|\widehat v\|_1$. Each path product therefore has $\ell^1$ norm at most 1. Summing at most $2^t$ accepting leaves,
$$
 |\langle\sigma_A,h\rangle|\le 2^t B_{q,N}.
$$
In the CFDA dimensional regime, $t\le\lfloor d/4\rfloor$ gives discrepancy $\le2^{-d/4+\sqrt d+O(1)}$, stronger than the proposed bound. This is an actual uniform nontrivial theorem for adaptive nonlinear observations of all coordinates; no cryptographic assumption.

For example, partition $N$ bits into $2t$ nonempty blocks and compute $h=(1-\chi)/2$ where $\chi=(-1)^{\sum_{j=1}^t b_{2j-1}(y)b_{2j}(y)}$ and each $b_i$ is the bit parity of its block. This genuinely depends on every input; it is not one parity or a low-coordinate observable. The Walsh norm of $\chi$ is $2^t$ by the exact four coefficients of the two-bit quadratic sign, each of magnitude $1/2$, and disjoint block character independence. Thus (2) also bounds this dense quadratic family for $t\le d/4$, even though its Walsh support grows like $4^t$. This shows directly why absolute Fourier mass, not just algebraic degree or the number of input sites, appears in the conditional high-complexity extension.

## 3. Second large-output positive model: Clifford + bounded magic

Consider any Clifford+T circuit with a single measured output bit, arbitrary Clifford gate count and $t$ uses of $T$ or $T^{-1}$. With all ancillas initialized to zero, let $h(y)$ be its acceptance probability. In the Heisenberg picture, the final effect is $(I-Z_j)/2$ conjugated by the entire unitary. Cliffords permute the Pauli basis up to sign, preserving the sum of absolute coefficients. A T gate leaves I,Z unchanged and maps X,Y to signed combinations of X,Y with each coefficient of modulus $1/\sqrt2$; hence it increases that sum by at most $\sqrt2$. Backwards propagation of $Z_j$ has Pauli $\ell^1$-norm at most $2^{t/2}$. On computational-basis inputs, a string containing X or Y has zero diagonal expectation (also on zero-initialized ancillas); a Z-only string becomes exactly the subset parity on the data bits. Gathering coinciding terms can only decrease the norm. The identity part contributes no discrepancy. Therefore
$$
 |\langle\sigma_A,h\rangle|\le \tfrac12\,2^{t/2} B_{q,N}.
 \tag{3}
$$
For $t\le d/2$, independently of the Clifford depth and $N\le 2^{\sqrt d}$, this is $\le 2^{-d/4+\sqrt d+O(1)}$. This actually allows an arbitrarily entangling stabilizer evolution and a growing number of non-Clifford gates. The resulting input function need not be a parity. No quantum circuit approximation or physical gap assumption enters.

An exact genuinely non-Clifford example: compute the AND of two input parities into a clean target with a Toffoli (7 T gates suffice), then measure. The data function $h(y)=b_1(y)b_2(y)$ has nonzero constant, both linear parity and mixed parity coefficients, all of magnitude $1/4$, with nontrivial Walsh $\ell^1=3/4$. The formula checks the actual cohomological trace of this nonlinear measurement rather than an energy spectrum or fixed-basis state weight enumerator. A genuinely interference-driven example uses three data bits (control $a$, targets $b,c$). Apply H on the control, CNOT fan-out to both targets, T to both targets, undo the fan-out, then H on the control and measure it. The two control paths acquire relative phase $\frac\pi4((-1)^b+(-1)^c)$. The acceptance probability is
$$
 h(a,b,c)=\tfrac12-\tfrac14(-1)^a+\tfrac14(-1)^{a+b+c}.
$$
It depends on all three inputs and includes a nontrivial mixed character. The code checks the full three-qubit matrix and Pauli expansion in exact algebraic numbers, not floating-point.

## 4. Sharp boundary theorems

**(a) Collision.** If the distinct-pole condition is dropped and two identical functions are included, their output bits always agree. A two-bit equality circuit distinguishes the source from uniform by exactly $1/2$, for arbitrarily large fields. More generally, if some nonempty $S$ gives $f_S=g^2+g+c$ as rational functions over $K$, its parity is constant on every good point where these functions are finite, so the associated parity tester gives a gap of $1/2$ in the absence of exceptional points. This is the cohomological connectedness wall. Conversely separate simple poles guarantee no such relation, as proved in architecture.md.

**(b) Unrestricted observations.** If $N>d+1$, the support mass argument gives
$$
 \|\sigma_A\|_{\mathrm{TV}}\ge 1-(q+1)2^{-N}.
$$
The bound is the best possible using only support size: the uniform distribution on any set of $q+1$ points has exactly that distance. For a fixed configuration, a nonuniform truth-table OR of equality tests for its at most $q+1$ outputs costs $O(Nq)$ Boolean gates and attains discrepancy tending to 1 when $N/d\to\infty$. It follows that even the same geometric current cannot obey a circuit-size-free law, or a law extending to all sizes $2^{(1+o(1))d}$ that include these recognizers. This proves an upper edge for the proposed observation threshold, not its sharp exponent. A quantum search for the seed gives an additional $O(2^{d/2}\mathrm{poly}(N,d))$ bounded-error upper edge by standard amplitude amplification; this is not needed for any reduction and is above $2^{d^{2/3}}$ for large $d$.

**(c) Full tiny-bias + short support do not imply circuit pseudorandomness.** Here is an explicit countermodel with the two key elementary features of the geometric source. Let $K=\mathbb F_{2^d}$, choose independent uniform $x,z\in K$, and form $M\le2^{\sqrt d}$ bits $v_i=\mathrm{Tr}(x z^i)$, $0\le i<M$. For any nonempty subset of those coordinates, conditional on $z$ the parity mean is 0 unless $\sum z^i=0$, when it is 1; the nonzero polynomial has degree $\le M-1$. Thus every nontrivial character mean has magnitude $\le (M-1)/2^d$, by the root bound. Independently sample $2d$ bits $a,b\in\mathbb F_2^d$ and append their $2d$ entries and one bit $a\cdot b$. For any character using the last bit, the Walsh coefficient of the sign $(-1)^{a\cdot b}$ is
$$
 2^{-2d}\sum_{a,b}(-1)^{a\cdot b+u\cdot a+v\cdot b}
       =2^{-d}(-1)^{u\cdot v}.
$$
For a nontrivial character not using that bit, the appended block mean is 0 unless it is trivial. By independence, the full source has every nontrivial parity mean at most $\max(M-1,1)2^{-d}$ in absolute value, seed length $4d$, efficient evaluation, and support at most $2^{4d}$ in $M+2d+1$ bits. Nevertheless an $O(d)$-gate circuit checks the last bit against the inner product and distinguishes by $1/2$. This remains true when $M$ grows exponentially in $\sqrt d$. All high-order parities can be tiny and the source exponentially sparse while a cheap genuinely nonlinear tester sees a deterministic relation. Therefore a proof based only on (1), low entropy, or scalar moment bounds cannot establish CFDA. The countermodel is not an Artin–Schreier simple-pole configuration.

A complementary obstruction is that the quadratic sign on $2t$ bits above has Walsh $\ell^1=2^t$ despite an $O(t)$ circuit. Taking $t=N/2$ shows why the triangle inequality (2) cannot be extrapolated to arbitrary polynomial-size testers.

## 5. Precise model-category separations (not logical independence)

For the next argument fix $N=2^{\lfloor\sqrt d\rfloor}$, $s=\lfloor2^{d^{2/3}}\rfloor$, $\eta=2^{-d^{1/4}}$. We show that sparse sources with the conjectured circuit norm exist nonconstructively, so the law is not forbidden by cardinality alone. Let $M=2^{\lfloor d/2\rfloor}$. Draw $M$ independent uniform strings of length $N$ and average their point masses. For any circuit acceptance function in $[0,1]$, Hoeffding's inequality gives failure probability $\le 2\exp(-2M\eta^2)$. The finite alphabet descriptions of circuits with $s$ gates and $N+O(s)$ wires, input flips and permutations number at most $\exp(O((N+s)\log(N+s)))$: describe a gate type, at most two wire labels per gate, the output measurement, and the relabelings. Since $M\eta^2$ grows like $2^{d/2-o(d)}$, it exceeds this logarithmic circuit count by an unbounded factor. A union bound gives a sparse multiset $R$ with all discrepancies $\le\eta$. The probability of repeated strings among the samples is $\le M^2/2^N\to0$, so a set also exists. This supplies no efficient generator or field geometry.

Now compare the three *source properties*, not truth values of unrelated open complexity conjectures.

1. $\mathbf F$: all circuit experiments within the size budget have small discrepancy.
2. $\mathbf R$: its range is not recognizable within that budget.
3. $\mathbf H$: its support hits every circuit acceptance set of uniform probability at least $1/3$ within that budget.

For sparse sources $\mathbf F$ implies $\mathbf R$ and $\mathbf H$ by the exact membership/support argument of reductions.md. Conversely change the good source $R$ to $R\times\{0\}$ (allow one extra data coordinate and adjust the circuit budget by a constant). An efficient recognizer for this range would recognize $R$ by hardwiring the last bit, which is impossible at the original budget. But the last-bit test distinguishes exactly by $1/2$. This separates the range property from the observation law in this model category. Alternatively keep the support $R$ unchanged but replace its uniform measure by $(1-\alpha)\operatorname{Unif}(R)+\alpha\delta_{r_0}$ for fixed $r_0\in R$ and $\alpha=1/2$. The support still hits **all** the same sets, and retains the same hard recognition problem, but a coordinate tester of the bit value at $r_0$ has discrepancy at least $1/4-\eta/2$. Thus even $\mathbf R\wedge\mathbf H$ is strictly weaker than $\mathbf F$ for these finite sparse-source models. The changed measure can be implemented with one additional fair seed bit given the sampler table.

This is a non-conjunction test with explicit transformations preserving both lower-bound and derandomization interfaces but destroying the current bound. It is **not** a proof that P!=NP plus PIT derandomization is logically weaker than CFDA in standard arithmetic/ZFC; that would be unjustified. Nor does it establish that this specific source is not equivalent to a known public-parameter subexponential-strength inversive PRG assumption. The latter is a Phase-2 priority.

## 6. A sharper genuine geometry barrier: the quadratic-subfield parity collapse

The following obstruction occurs with **distinct poles and full geometric Artin–Schreier monodromy**, so it is much stronger than the collision or cardinality barriers.

**Theorem (subfield collapse at the square-root output scale).** Let $m\ge1$, $K=\mathbb F_{2^{2m}}$, $H=\mathbb F_{2^m}\subset K$, and take all $N=|H|=2^m=\sqrt q$ finite poles $a\in H$, with $f_a(x)=1/(x-a)$. Then for every $x\in\mathbb P^1(K)\setminus H$, the XOR of all $N$ output bits is zero. Consequently a parity circuit with $O(N)$ gates has discrepancy exactly $1/2$, unconditionally. The cover still has full elementary abelian geometric monodromy by simple-pole independence.

**Proof.** The product $\prod_{a\in H}(T-a)=T^{2^m}+T$, whose derivative is $1$, gives by logarithmic differentiation
$$
 \sum_{a\in H}\frac{1}{x-a}=\frac{1}{x^{2^m}+x}.
$$
For $x\in K\setminus H$, $z=x^{2^m}+x\ne0$ and $z^{2^m}=z$, since $x^{2^{2m}}=x$. Thus $z^{-1}\in H$. Its absolute trace from $K$ is zero because every element of $H$ has relative trace $h+h=0$ in the quadratic extension. At infinity every summand is zero. Linearity of trace proves the claim. Adding other distinct poles outside $H$ does not change this parity identity on the smaller good domain. The genus of the full-parity double cover is $2^m-1$; this also gives an actual point count close to the Hasse–Weil scale, explaining why the dimension bound cannot be removed merely from geometric connectedness. $\square$

In fact for the exact subfield configuration the full-character mean is 1, all good nonpole fibers split, and $\#C_{[N]}(K)=2(q+1-N)+N=2q+2-N$. Its Frobenius trace is $-(q+1-N)$. The ratio of the absolute trace to the Weil upper bound $2(N-1)\sqrt q$ tends to $1/2$, a nondegenerate arithmetic obstruction at square-root output scale. This does not refute CFDA because $N\le2^{\sqrt d}\ll 2^{d/2}$.

**More general exact quotient law.** Let $H\subset K$ be any additive $\mathbb F_2$-subspace of dimension $m$, $L_H(T)=\prod_{a\in H}(T-a)$. It is an additive polynomial with nonzero constant derivative $c_H$. Indeed induct on $m$: adjoining $b\notin H$ replaces $L_H(T)$ by $L_H(T)L_H(T-b)=L_H(T)^2+L_H(b)L_H(T)$, still additive with derivative multiplied by $L_H(b)\ne0$. For any union of distinct cosets $b_j+H$, group the outputs by coset and XOR each group. The resulting bit at that coset is
$$
 \operatorname{Tr}_{K/\mathbb F_2}
 \frac{c_H}{L_H(x)-L_H(b_j)}.
$$
On finite good points the original uniform measure pushes through $L_H$ to uniform on its image $V=L_H(K)$ minus the indicated coset images, since each fiber has exactly $2^m$ points. The infinity atom of the projective source has mass $1/(q+1-N)$ and maps to the all-zero block-parity word. This is an exact renormalization/collision-like operation on the current, but the smaller source now lives on an additive subspace, not automatically a full field. It supplies a structured Phase-2 attack even within the proposed interior. The quadratic-subfield case is the special case $V=H$ where the relative trace destroys the observed mark. No general theorem asserting smaller-subspace pseudorandomness is used.

The code checks the full subfield identity and every good-point parity for $m=1,\ldots,6$, including the exact Frobenius point-count formula. This is a substantive geometric obstruction; a successful proof of CFDA must quantify the distance from such degeneracies, not simply count branch points.
