# Three-resource phase diagram: proven observations, refuted walls and open interior

This is a finite quantitative atlas and a three-axis picture of **known** regions, not a complete solution of circuit complexity. Keep the binary CFDA core exactly as in XXIX. Put
$$
q=2^d,\quad N\le 2^{a d^\alpha},\quad S\le2^{b d^\beta},\quad
\eta=2^{-c d^\gamma},\qquad a,b,c>0.
$$
The axes are logarithmic coordinates $\alpha=\log_d\log_2 N$, $\beta=\log_d\log_2 S$, $\gamma=\log_d\log_2(1/\eta)$ (with nontrivial positive logs); the display uses fixed exponents and separate coefficients. Original CFDA is $(1/2,2/3,1/4)$, unit coefficients. Axis zero as a *limit* can include polynomial resource sequences, whereas fixed exponent zero and fixed prefactor only gives constant resource. At exponent one, coefficients and polylogarithmic factors matter. $q$ is binary; for fixed other characteristic see below.

“Refuted” means an infinite sequence of legal configurations and observations defeats the upper bound. An unconditional theorem for a **restricted observation class** is not a theorem for every circuit with the same gate budget. We explicitly distinguish elementary gate count $S$, parity decision-tree depth $t_{\rm P}$ (one parity can query all bits), Clifford+$T$ non-Clifford count $t_{\rm T}$, data light-cone size $k$, and individually listed output words $M$. The diagram is illustrated in [phase-diagram.svg](phase-diagram.svg).

Let $Q=q+1-N$, $B=2(N-1)\sqrt q/Q$. The sharper individual character bound of XXIX–XXX is
$$
|\widehat\mu(I)|\le \frac{2(h-1)\sqrt q+N-h}{Q},\qquad h=|I|\ge1.
\tag{1}
$$
In the entire one-pole native source $N=1$ the bit is exactly uniform.

## 1. Quantitative upper atlas: unconditional positive regions

| Observation model | Resource | Unconditional discrepancy upper bound |
|---|---|---|
| One parity | support $h$ | $(2(h-1)\sqrt q+N-h)/(2Q)$ |
| Any bounded observation | nonconstant Fourier mass $L$ | $BL$ |
| Adaptive parity decision tree | $t_{\rm P}$ | $2^{t_{\rm P}}B$ |
| Clifford+$T$ (clean zero ancillas) | $t_{\rm T}$ | $2^{t_{\rm T}/2}B/2$ |
| Complete observation on $k$ coordinates | native projection | (2) |
| Full fan-in-two circuit of gate count $S$ | $k\le\min(N,S+1)$ | (2) |
| Explicit word table | $M$ listed words | $\sqrt{M(2^{-N}+B^2)}+M2^{-N}$ |
| Fixed nonadaptive parity queries followed by any test | parity rank $\rho$ | $B\sqrt{2^\rho-1}/2$ |
| Real Walsh degree $\le r$ | $r$ | $(B_r/2)\sqrt{\sum_{j=1}^r\binom Nj}$, $B_r=\max_{1\le h\le r}(2(h-1)\sqrt q+N-h)/Q$ |
| Affine read-once DNF/CNF; arbitrary rare-clause-count predicate | independent clause count $m$ and mean $\lambda$ | (3), (4) |

Each upper bound can be capped at one. See XXIX calibration.md, XXX finite-field-audit.md and attack-audit.md for their proofs. In particular real Walsh degree is not Boolean polynomial degree modulo 2; a bent quadratic has large real Fourier degree.

**Light-cone theorem.** Delete unused coordinates and enlarge to the native $k$-pole domain. Localization/deletion changes total variation by at most $(N-k)/(q+1-k)$, while Parseval and Cauchy–Schwarz on the native cube give
$$
\boxed{|\langle\mu-U,h\rangle|\le
\frac{(k-1)\sqrt q}{q+1-k}\sqrt{2^k-1}+
\frac{N-k}{q+1-k}.}
\tag{2}
$$
If the observer is constant, use discrepancy zero; otherwise $k\ge1$. Backward propagate the final measured effect support through each gate. A one-wire gate leaves support size unchanged, a two-wire gate meeting the support can add at most one wire. Thus at most $S+1$ initial wires, including ancillas, are relevant. The data light cone has $k\le\min(N,S+1)$, regardless of the arrangement of clean ancillas. This is a genuine theorem for **all** circuits at suitably small light-cone size. For $k\le u d$, fixed $u<1$, and $N=2^{o(d)}$, the two error terms are $O(d\,2^{-(1-u)d/2})$ and $2^{-d+o(d)}$. They are $o(2^{-c d^\gamma})$ whenever $\gamma<1$.

**Nonlinear regions.** By the Bonferroni proof in XXX, write $\delta$ for a small target tolerance and $T=\lceil4e(\log(1/\delta)+1)\rceil$. For the independent affine-parity read-once clause families the exact proof gives the conservative bound
$$
|\langle\sigma,H\rangle|\le 3\delta+2B(m+1)^{T+1}.
\tag{3}
$$
For arbitrary bounded predicates of independent rare clause counts with uniform mean $\lambda$ the Newton sandwiches give
$$
|\langle\sigma,h(K)\rangle|\le
2(3^{T+1}+1)\frac{\lambda^{T+1}}{(T+1)!}
+2B(4(m+1))^{T+1}.
\tag{4}
$$
These follow by taking the upper/lower expectation discrepancies separately; the constants have slack. With $m\le N$, $\delta=o(\eta)$ chosen on the $\log(1/\eta)$ scale, and $\lambda=O(d^\gamma)$, choose $T=O(d^\gamma)$ sufficiently large compared with the latter constant to make the factorial term $o(\eta)$. Then $B(m+1)^{O(T)}=2^{-d/2+O(d^\alpha+d^{\alpha+\gamma})}=o(\eta)$ whenever $\alpha+\gamma<1$. This proves that whole region **for these nonlinear test classes**, not all $S$-gate circuits. At the equality boundary, coefficients in $T\log_2m$ must be compared with the Weil exponent.

For $N=2^{ad}$ with $0<a<1/2$, $B=2^{-(1/2-a)d+O(1)}$. If $t_{\rm P}=ud$ or $t_{\rm T}=ud$, the sufficient linear error exponents are $c<1/2-a-u$ and $c<1/2-a-u/2$, respectively. At any equality compare actual prefactors. If $N=2^{o(d)}$, these respective resource-restricted classes have positive sublinear-error results for $u<1/2$ and $u<1$. More precise finite formulas above govern the full region; mere knowledge of $S=2^{d^\beta}$ does not bound a circuit's non-Clifford count by $O(d)$.

## 2. New actual error floors: Cauchy interpolation and moments

**Theorem 1 (legal configuration error floor).** For even $h=2r\ge2$ with $h\le q/2$, there exists a legal configuration of $h$ distinct finite simple poles and a parity on at most $h$ output bits with discrepancy $\gg\sqrt{h/q}$, using at most $h-1$ CNOT gates and a possible output flip. The absolute implied constant is universal for all sufficiently large $q$. This is an actual arithmetic lower bound, not a bound saying that the Weil upper estimate is weak.

Choose any $h$ distinct finite poles. Temporarily sample independent residues $c_i$ uniformly from $K$, allowing zero. Let $Q_0=q-h$ and
$$
T(c)=\sum_{x\in K\setminus A}(-1)^{\operatorname{Tr}\sum_i c_i/(x-a_i)}.
$$
At any $j\le h$ distinct good points, the evaluation map $K^h\to K^j$ has full row rank: choose any $j$ columns, the Cauchy determinant with distinct rows and columns and disjoint sets is nonzero (or multiply each row by the product of those $j$ denominators, obtaining an invertible evaluation matrix of the $j$ independent Lagrange numerator polynomials). Thus the field evaluations are independent uniform, and so are their trace bits. The summands in $T$ are $h$-wise independent Rademacher variables under residue sampling. In the $2r$-th moment the tuples with exactly $r$ distinct indices, each duplicated, contribute $(2r-1)!!(Q_0)_r$, and other terms are either zero or one in expectation. Hence
$$
\mathbb E_c T^{2r}\ge(2r-1)!!(Q_0)_r.
$$
The all-zero residue vector contributes $q^{-h}Q_0^{2r}\le1$. Therefore some nonzero residue vector has
$$
|T|\ge((2r-1)!!(Q_0)_r-1)^{1/(2r)}\gg\sqrt{hq}.
$$
The last comparison follows from $(2r-1)!!\ge r!$, $(Q_0)_r\ge(q/4)^r$, $r!\ge(r/e)^r$; subtracting one changes the bound by at most an absolute factor for large $q$. Replace any zero residue by an arbitrary nonzero residue but omit its index from the parity. All $h$ punctures and the tested sum remain unchanged, and infinity contributes one. The discrepancy for the parity equality test is $|T+1|/(2(q+1-h))\gg\sqrt{h/q}$. This establishes the claim with a legal *distinct-pole* configuration.

**Theorem 2 (strict $q^{-1/2}$ error boundary).** Fix $r\ge2$ and $h\ge2r$. From the same exact independence,
$$
\mathbb E T^{2r}=(2r-1)!!q^r+O_h(q^{r-1}),\qquad
\mathbb E T^{2r-2}=(2r-3)!!q^{r-1}+O_h(q^{r-2}).
$$
Indeed, the maximal number of distinct indices in nonzero terms is $r$ (respectively $r-1$), and all other contributions have lower order. Removing all residue vectors with any zero does not change the leading terms: the all-zero vector contributes $O(1)$ and for other vectors simple-pole Weil (on the actual active poles, with boundary correction) gives $|T|=O_h(\sqrt q)$, while probability of any zero is $O(h/q)$. Divide the two moments restricted to nonzero residues. Their ratio is at most the maximum squared value of $T$, giving
$$
\max_{c_i\ne0}|T|/\sqrt q\ge\sqrt{2r-1}-o(1).
$$
Thus the full parity on a legal fixed-$h$ configuration achieves discrepancy at least
$$
\boxed{\left(\frac{\sqrt{2r-1}}2-o(1)\right)q^{-1/2}.}
\tag{5}
$$
With $r=3,h=6$, the prefactor is $\sqrt5/2>1$. Given any fixed prefactor $C$, choose a fixed sufficiently large $r$ to beat $Cq^{-1/2}$. No conjectural independence/equidistribution of Frobenius traces is used.

For resource caps, choose any even $h\le\min(N_{\rm cap},S_{\rm cap}+1,q/2)$ and take the actual configuration of length $h$ (the conjecture is an upper-cap quantifier). For linear output and gate exponent coefficients $a,b$ with $\alpha=\beta=1$, the moment floor refutes $\gamma=1,c>(1-\min(a,b,1/2))/2$ by taking $h$ at the corresponding power of $q$; it also gives stronger finite restrictions up to $q/2$. The cutoff $1/2$ in that simple phase row uses the fact that simultaneous larger scales already have constant-gap parity attacks. For sublinear $\alpha,\beta$, growing $h$ gives the $q^{-1/2}$ scale times an unbounded factor, ruling out fixed prefactors at the exact linear error wall. This does not refute the original $\gamma=1/4$.

## 3. Exact domain-deletion wall

Take the infinity pole marked by $f=x$ so that the native affine domain has balanced trace. If $N-1\le q/2$, choose the other $N-1$ finite punctures from the trace-one fiber, with any legal marks. The first coordinate zero-test gap is exactly
$$
\boxed{(N-1)/(2(q+1-N)).}
\tag{6}
$$
Once all trace-one points can be removed, the one-bit observation is deterministic. If $N\sim C q^a$, $0<a<1$, linear error exponent $c>1-a$ is impossible, with prefactors relevant at equality (leading gap $Cq^{a-1}/2$). For $N=C_1q+o(q)$ with $0<C_1<1$, the limiting gap is $\min(C_1/(2(1-C_1)),1/2)$. This is a sampling-domain effect even with full geometric monodromy and a one-coordinate observation.

## 4. Constant-gap failure walls

**Native parity.** In square fields $q=s^2$, the legal weighted subfield examples have length $s-1$ and deterministic full parity, using $s-2$ CNOTs. If the output and gate caps dominate these *actual* quantities, choose that configuration to refute any target error tending to zero. At $\alpha=\beta=1$ this covers coefficients $a,b\ge1/2$ under the unit-prefactor convention (or exact caps as given). The global native threshold now has the stronger bound from XXX and F64 classification; it is not generally equal to $s-1$. Larger supports on the same field can add extra poles and omit coordinates in the parity, so constant parity persists on the smaller good domain; useful failure requires gate budget for the tested parity, not merely $N\ge N_{\min}$.

**Projected membership.** If the output cap admits $k=d+4$ or more bits, choose a legal configuration with $N=k$ (or project a larger source). The projected support has at most $q+1$ words, so uniform mass is at most $(q+1)/2^k\sim1/16$, whereas generated support mass is one. A nonuniform lookup classifier storing the support and checking equality takes $O(dq)$ elementary Boolean gates (and constant reversible overhead), an upper attack cost, not a lower bound.

A counted quantum attack searches for an affine good seed matching the $k$ observed bits, and handles the infinity word separately. Choose $N=k$ when refuting a universal capped law so checking all the excluded poles costs only polynomial in $d$. For a given candidate, reversible field evaluation and comparison cost $\mathrm{poly}(d)$ gates; standard bounded-error quantum search over $q$ seeds costs $O(\sqrt q\operatorname{poly}(d))$ gates and rejects nonmembers exactly when verifying the candidate. A standard randomized schedule handles an unknown number of witnesses (or the usual bounded-error OR algorithm with verification); it gives constant success for every member. A mixture over schedules can be realized by counted randomness or a fixed circuit attaining its averaged distinguishing advantage. If necessary choose $k=d+O(1)$ with a larger fixed margin below the search success constant. Under uniform bits the chance of any member is $O(2^{d-k})$, so the generated vs uniform gap is bounded below by a positive constant. This refutes $\beta=1,\ b>1/2$ when the output cap admits $d+O(1)$, but **not** the exact gate cap $S=Cq^{1/2}$ by hiding polynomial overhead. Classical table attack similarly has scale $\beta=1,b>1$. The original CFDA $\beta=2/3$ is below these known costs.

**Changed source classes.** Non-simple pole coboundaries yield a deterministic mark with constant complexity. Repeated poles with independent residue bases at two sites yield $N=2d$ and polynomial-size nonlinear break $1-(q-1)/q^2$ despite full geometric monodromy and small single-parity biases. These are failure regions only of the proposed enlargements of the source class: they occur at limiting $\alpha,\beta=0$ in the logarithmic-coordinate picture, not inside the exact distinct-simple-pole core.

## 5. Diagram and exact linear-boundary bookkeeping

| Region or boundary | Status at the specified resource |
|---|---|
| $0<\alpha,\beta,\gamma<1$ | **Open for unrestricted circuits**, including CFDA point $(1/2,2/3,1/4)$ |
| $\alpha+\gamma<1$ | Proved for affine read-once DNFs/CNFs and rare-clause-count predicates |
| $k\le ud,u<1,N=2^{o(d)},\gamma<1$ | Proved for **every** observation of that light-cone size |
| $t_{\rm P}\le ud,u<1/2$ or $t_{\rm T}\le ud,u<1$, $N=2^{o(d)},\gamma<1$ | Proved for respective experiment class |
| $\gamma=1,c>1/2$ (and at $c=1/2$ with six sites and constant-size parity) | Refuted by actual moment floor |
| $\alpha=\beta=\gamma=1,\ c>(1-\min(a,b,1/2))/2$ | Refuted by growing-support moment floor |
| $\alpha=\gamma=1,\ c>1-a,\ 0<a<1$ | Refuted even by one bit (deletion) |
| $\alpha=1,N=\Theta(q)$ | Refuted for vanishing error |
| $\beta=1,b>1/2$ and output cap admits $d+O(1)$ bits | Quantum refutation by projected membership |
| $\alpha=\beta=1,a,b\ge1/2$ with unit-prefactor caps | Constant parity refutation |
| $\beta=1,b=1/2,a<1/2$ | Exact gate boundary not settled by Grover alone |
| Complement of those regions/intersections | Not classified |

Use (1) when active support $h$ is much smaller than $N$: the two terms have scales $h/\sqrt q$ and $N/q$. The real resource diagram has coupled surfaces, including finite exact thresholds and coefficients, not merely exponent triples. Neither a gap between a generic attack and the core budget, nor a positive bound for a restricted observation class, proves an explicit circuit lower bound for all circuits.

## 6. Unified fixed-alphabet wild/tame extension

For any fixed prime $p$, use $L=\log_2 q=d\log_2p$ as the bit-scale field parameter to keep the exponential phase constants comparable. If instead using degree $d$ directly, coefficients along exponent-one walls acquire the factor $\log_2p$. For $m$ fixed dividing $q-1$, Kummer sources likewise use $L$ rather than the degree alone.

| Structure | Wild Artin–Schreier | Tame Kummer |
|---|---|---|
| Alphabet | $\mathbb F_p^N$ | $(\mathbb Z/m)^N$ |
| Standard marks | distinct simple poles | $f_i=x-a_i$, distinct zeros |
| Pure character $H^1$ dimension | $2(h-1)$ | $r_b-2$ |
| Active points | $h$ wild simple poles | $r_b=h+1_{\sum b_i\not\equiv0\bmod m}$ tame points |
| Extra punctured lines | $N-h$ | $N+1-r_b$ |
| Good-domain cardinality | $q+1-N$ | $q-N$ |
| Square subfield collapse | all primes $p$, $q=s^2$ | $m\mid s+1$ |

The unified typed object is still $R\pi_!\mathcal L_\chi$ on the relative punctured curve from XXX, with exact finite étale torsor reindexing and localization triangle (the pure/weight-zero trace split is for traces, not a functorial split across collisions). In wild characteristic reduction is modulo $g^p-g$ and residues are added at a collision; in tame characteristic the product of functions is reduced by powers and valuations modulo $m$ determine active points. Projective coordinate change transports rational functions and all punctures, Frobenius transports configurations and characters, field extension of a fixed cover powers Frobenius. Deletion enlarging the domain contributes the exact mixture correction (6's mechanism); fixed-domain reindexing is exact. The ideal reference law pushes under a surjection to uniform but under a nonsurjection only to uniform on its image. Do not lose that reference label.

For observations of a fixed alphabet $p$, Parseval's factor is $\sqrt{p^k-1}$, so compare $k\log_2 p$ input bits with the binary light-cone scale. The moment floor extends to every fixed $p$: with freely sampled additive residues as before, uniform complex signs $\xi^{\operatorname{Tr} f(x)}$ are $h$-wise independent by Cauchy rank. In the $|T|^{2r}$ moment, match $r$ distinct positive indices with their conjugate indices by any permutation; the contribution is $r!(q-h)_r$, all other terms nonnegative (zero or one). With $h=2r$, all-zero contribution $\le1$, we obtain $|T|\gg\sqrt{hq}$ just as before. Some parity-value indicator must have discrepancy at least $|\widehat\mu|/p$ by the triangle inequality for the $p$ probabilities. Fixed-$p$ encoded modular addition takes constant reversible gate overhead per coordinate, so this gives the same exponent wall. The tame Kummer family lacks this arbitrary additive-residue Cauchy interpolation, so a corresponding moment theorem is **not** automatically inherited. Its conductor and subfield-coset collapse formulas remain valid independently.

**Resource lock.** Clifford+$T$ means one-/two-wire elementary gates, basis input and initially clean zeros, a single final basis measurement; no uncounted adaptive oracle, quantum state, advice memory, arbitrary gate or free classical postprocessing. Any used new ancillary wire is incident to a counted gate; at most $O(S)$ clean ancillas, and the light cone is bounded even when unused wires are present. Fixed nonbinary alphabets are encoded in canonical basis bits with explicit fixed-size reversible arithmetic. Coherent lookups among the supplied classical words must be compiled and counted; a full hidden-function oracle is absent. This is the original model, not an enlarged idealized oracle model.

## 7. Optional quantitative refinement (NOT the core)

For research beyond the original $(1/2,2/3,1/4)$ law, define $D(q,N,S)$ to be the worst marked discrepancy with the stated resource caps. Its monotonicity in the caps is immediate. One may ask the **separate stronger CFDA-Q question**: do absolute constants $A,B\ge1$ exist such that for every fixed $\delta>0$,
$$
D(q,N,S)\le C_\delta\, q^{-1/2+\delta}(1+N)^A(1+S)^B
$$
through some specified genuinely nontrivial region of the binary core, with the intended uniformity in configurations? If true for the entire original core, it would imply original CFDA (choose $\delta<1/2$ and note that the polynomial factors in the sublinear-exponent caps are $2^{o(d)}$). This is not a proved theorem or a second core hypothesis; both constants and the region would require study. It is deliberately separated from the $q^{-1/2}$ fixed-prefactor law refuted by (5), and must respect (6), the moment floor, and the constant-gap walls. Likewise a fixed-alphabet version with separately specified circuit encoding is an independent possible extension, not implied by binary CFDA.

The complete *known* phase picture consists of the finite inequalities above and the intersections table. Unresolved cells are marked unresolved; no diagram can convert those into a solved classification.
