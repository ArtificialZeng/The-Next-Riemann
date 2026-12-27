# Circuit–Frobenius Discrepancy Architecture (CFDA)

**Original proposed architecture; open conjecture. Campaign II, Phase 1.** The home is Boolean, algebraic and quantum computational complexity, not analytic number theory. The algebraic-geometric input is a finite-field curve and its character local systems. The aim is to lift the Weil bound for individual geometric characters to a complexity-filtered trace estimate for nonlinear observations. No such lift is asserted as a theorem.

## 1. The source and its canonical current

Let $d\ge1$, $q=2^d$, $K=\mathbb F_q$, and let $A=(a_1,\ldots,a_N)$ be distinct $K$-points of $\mathbb P^1$. Choose $f_i\in K(\mathbb P^1)$ with exactly one pole, at $a_i$, of order one. Such choices are exactly $c_i/(x-a_i)+e_i$ for finite $a_i$ and $c_i x+e_i$ for $a_i=\infty$, where $c_i\ne0$. Put $U=\mathbb P^1(K)\setminus A$, $Q=q+1-N$. Define the geometric bit map
$$
  G_A(x)_i=\operatorname{Tr}_{K/\mathbb F_2} f_i(x),\quad
  \mu_A=(G_A)_*\operatorname{Unif}(U),\quad
  \sigma_A=\mu_A-\operatorname{Unif}(\mathbb F_2^N).
$$
Here the notation $A$ includes all $f_i$. All statements are uniform in these choices, not just a generic configuration. Bits are classical inputs. Let $D_A=\mathrm{diag}(\sigma_A(y))$ on the computational basis of $\mathbb C^{2^N}$; this is a trace-zero signed density operator, not a physical density matrix.

For $S\subseteq[N]$ let $\chi_S(y)=(-1)^{\sum_{i\in S}y_i}$, $f_S=\sum_{i\in S}f_i$. Walsh coefficients of an observation $h:\{0,1\}^N\to[0,1]$ are
$$
 \widehat h(S)=2^{-N}\sum_y h(y)\chi_S(y).
$$
The entire current is determined by its coefficient functions
$$
 Q\widehat\mu_A(S)=\sum_{x\in U}(-1)^{\operatorname{Tr} f_S(x)}.
$$
For $S\ne\varnothing$, the Artin–Schreier cover $C_S:y^2+y=f_S(x)$, smooth projective model, is geometrically connected: a rational function $g^2+g$ has even pole order at every pole of $g$; $f_S$ has $|S|$ simple poles. Its genus is $|S|-1$. At each pole there is exactly one rational point (ramification index 2, different exponent 2). Everywhere else the fiber has $1+(-1)^{\operatorname{Tr} f_S(x)}$ points. These statements also hold at infinity when it is a pole. The genus follows from Riemann–Hurwitz: $2g-2=-4+2|S|$. For the local different computation, a uniformizer $t$ at a pole satisfies $f=c/t+O(1)$; on the cover $v(t)=2,v(y)=-1$, and $1/y$ is a uniformizer. The nontrivial involution sends $1/y$ to $1/(y+1)$; their difference has order 2, the different exponent.

Fix any odd auxiliary prime $\ell$. Define $W_S$ as $H^1(C_{S,\bar K},\mathbb Q_\ell)$ (geometric Frobenius, trace convention $\#C_S(K)=q+1-\mathrm{Tr}(F_q|H^1)$) together with one one-dimensional Frobenius line of eigenvalue $(-1)^{\mathrm{Tr}f_S(a)}$ at every $a\in A\setminus\{a_i:i\in S\}$. The lines are the corresponding fibers of the quadratic Artin–Schreier character local system; only their trace is used. Counting fibers gives exactly
$$
 \widehat\mu_A(S)=-Q^{-1}\mathrm{Tr}(F_q|W_S).
$$
Equivalently these traces are those of compactly supported first cohomology on the punctured line (the nontrivial character has no degree-zero or degree-two contribution). We need only the elementary point-count identity, not a cohomological conjecture. On the trivial character the difference current is zero. Fourier inversion gives the **exact circuit–cohomology transform**
$$
 \langle\sigma_A,h\rangle=\operatorname{Tr}(D_A E_h)
 =-Q^{-1}\sum_{S\ne\varnothing}\widehat h(S)\mathrm{Tr}(F_q|W_S),
 \qquad E_h=\mathrm{diag}(h(y)).
$$
No absolute value is taken termwise in the conjecture; the signed cancellation of the entire sum is the target. For a quantum circuit on a basis input, $E_h$ is the diagonal part of the actual acceptance effect. Off-diagonal quantum evolution is not discarded before computing that effect.

## 2. Functorial typed structure

The source is the simultaneous finite étale cover on the punctured projective line defined by the equations $u_i^2+u_i=f_i$. Its deck group is $\mathbb F_2^N$: the classes of the $f_i$ are independent in $\bar K(x)/(g^2+g)$ by their separate simple poles, and successive Artin–Schreier extensions then give the full elementary abelian group. For example, if a new root lies in the existing multiquadratic extension, the differences under the deck group define a linear additive character; subtract the corresponding sum of existing roots to obtain a rational root in the base field, contradicting independence. The pushforward character system has tensor law $\mathcal L_{f_S}\otimes\mathcal L_{f_T}=\mathcal L_{f_{S\triangle T}}$. The output current includes **every** character and its signed pairing with the full observation, not just a list of dimensions or norms.

- Changing projective coordinates by $\mathrm{PGL}_2(K)$ transports the source by a bijection of $U$, preserving its measure and all trace pairings. Field isomorphisms transport absolute trace exactly.
- Permutations of labels transport the bit tensor factors. Adding constants $e_i$ effects coordinatewise bit flips. We allow affine input literals and coordinate permutations free in the circuit filtration to make this invariance exact.
- Deletion of a pole/coordinate has a typed boundary correction: projection of the old source is the new pushforward restricted to the old $U$; its total variation distance from the newly normalized source is at most $(N-N')/(q+1-N')$. In particular there is no tacit exact marginal consistency when the punctured domain changes. Keeping a fixed larger domain makes the projection exact.
- At collision, one must replace the character by the Artin–Schreier class of the sum of the rational functions. Equal marks have exact parity zero; distinct residues at the same pole add, possibly canceling. The connected-cover assertion is for distinct simple poles, not all degenerations.
- Over field extensions these same local systems have powered Frobenius; this is a coherent tower for any fixed marked configuration. In the complexity regime the configuration itself also grows. Exchanging these limits is not justified.

## 3. The single proposed law (CFDA)

Use the fixed universal finite quantum gate alphabet Clifford + T (single-qubit H, S, X, T and inverses, two-qubit CNOT), allowing basis input literals, zero ancillas, and a single final computational-basis measurement; count gates with fan-in at most 2. Ancilla number is at most $N+O(S)$, unused ancillas irrelevant. Let $\mathcal E_{N,S}$ be the acceptance functions of such circuits of at most $S$ gates, with arbitrary nonuniform wiring, free coordinate order and bit flips. Classical Boolean circuits are included with a constant-gate overhead via reversible Toffoli simulation and fresh ancillas. Classical randomization is unnecessary in the definition since convex mixtures obey the same bound. Define the complexity-filtered seminorm on signed sources
$$
 \|\sigma\|_{N,S}=\sup_{h\in\mathcal E_{N,S}}|\langle\sigma,h\rangle|.
$$

**CFDA conjecture.** There is an absolute integer $d_0$ such that, for every $d\ge d_0$, every $1\le N\le\lfloor2^{\sqrt d}\rfloor$, every distinct simple-pole marked configuration above, and $S\le\lfloor2^{d^{2/3}}\rfloor$,
$$
 \boxed{\|\sigma_A\|_{N,S}\le 2^{-d^{1/4}}.}
$$
Equivalently this is the bound on the signed circuit–cohomology transform above. The exponents are explicit proposed safe-interior parameters, not claimed optimal. In the intended asymptotic slice $d=\lceil(\log_2 N)^2\rceil$, the seed has $O(\log^2 N)$ bits, the experiment budget dominates every polynomial in $N$, and the error tends to zero. No assumption of efficient full density-operator construction is made: the source is efficiently sample-evaluable given a point and a field representation, whereas its diagonal matrix is exponentially large.

The law is a specific uniform geometric version of strong circuit pseudorandomness. It is not a new definition of PRGs in general. Earlier inversive generators already study these coordinate functions and ordinary Fourier tests; the proposed high-complexity cohomological trace regime and uniform quantum circuit extension, not the trace map itself, are the research hypothesis. Its novelty relative to all existing cryptographic formulations is provisional (see audit). In particular we do **not** claim it follows from Weil bounds, ordinary polynomial-time PRG assumptions, or existing hardness–randomness theorems.

## 4. One mechanism, several uses

All reductions use the same fixed signed source, with the same seed dimension and observation budget. The membership test for the geometric range, the randomized PIT evaluation experiment, and the isolated-witness counting polynomial give distinct observables against the **same** trace current. No axiom separately asserting a circuit lower bound or separately providing a hitting set is present. The architecture connects finite-field geometry (a functorial family of Artin–Schreier cohomologies), Fourier/tensor analysis (the signed character expansion), and computational complexity (the circuit-filtered observation norm, including quantum gates). This is a structural non-conjunction at the level of definitions; literal independence from a combination of complexity conjectures is not proved.

See reductions.md for the two principal open targets (Boolean nonuniform NP lower bounds / quantum NP separation, and general deterministic quasipolynomial PIT) plus finite-field Valiant separation, the latter already independently announced in November 2026 and not counted as a new unresolved pillar. See calibration.md for actual theorems and sharp failed strengthenings.
