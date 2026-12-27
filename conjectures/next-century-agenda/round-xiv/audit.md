# Round XIV — adversarial audit and literature boundary

27 December 2026. This round retains one existing open flagship-track conjecture (UFZT), with two new conditional bridges, not a newly proved SSS+ conjecture. No fifth flagship is admitted. Original/Selected attribution refers to the project’s internal research provenance; it is not a claim of globally established priority.

## 1. Audit of the proposed exceptional-zero route

| Proposed link | Disposition |
|---|---|
| Odd quadratic character, \(q\mid N\), prime pair | Exact: a pair of primes exceeding \(q\) contains exactly one \(\chi=+1\) prime. |
| Large prime scarcity | Proved in Section 4.1 using the positive convolution \(1*\chi\), elementary harmonic sums, completed-L identity, and classical class-number lower bound. The published wider result is Tao–Teräväinen Prop. 3.5. |
| Individual Goldbach upper bound \(O((1-\beta)\log N\,\mathfrak S(N) N/\log^2 N)\) | Not asserted or needed; the reduction uses an elementary progression sieve and averages on disjoint polynomial-scale windows. A pointwise estimate with an exact singular series requires additional work. |
| “Almost all integers have the character parity” | Not justified. Ramified primes, small exceptional primes and parity of valuations vs distinct prime factors are separate obstacles. Weighted relative error at the rare corner is stronger still. |
| Complex zero row at \(O(1/\log\log X)\) | Exactly obtained with strictly positive finite parity-tilted binomial polynomials, including a higher-order model invisible to all proper marginals. Not asserted for actual arithmetic solely from the exceptional-zero hypothesis. |
| Fixed-tube character gap \((1-\beta)\log q\ge c\) | Not obtained from UFZT. A novel negative-activity/periodic-shift argument for **both** parities gives \(1-\beta\gg_\varepsilon(\log q)^{-1-\varepsilon}\) and \(L(1+iv,\chi)\gg 1/\log(q(2+|v|))\) in modulus, all nonprincipal primitive characters, with quantitative subpower loss in the gap. |
| Shrinking tube \(\delta_X\log\log X\to\infty\) | Independently gives for odd characters \((1-\beta)\log q\ge \exp[-(\log q)^\varepsilon]\) for every \(\varepsilon>0\) and sufficiently large \(q\); possible even-character version with bounded nonresidue multiplier. The stronger fixed-width signed argument cannot be used without a fixed negative activity. |
| Effective class number | Fixed tube gives conditional \(h(-q)\gg\sqrt q/\log q\); shrinking tube gives weaker subexponential-in-log loss by an additional classical effective zero-free-region input. “Effective” is relative to supplied effective uniform tube witnesses; the open hypothesis supplies no numerical constants today. |
| RH/GRH | No such implication proved. No location of general nonreal zeros is asserted. |

The new proof avoids a major scaling error: the signed function is \((-t)^{\omega(n)}\), not completely multiplicative \((-t)^{\Omega(n)}\). Its Euler factor is \((1-(1+t)\chi(p)p^{-s})/(1-\chi(p)p^{-s})\). Both real and vertical weight shifts are made *before* Cauchy–Schwarz; hence block bounds suffice even for Abel limits, without assuming a short-interval estimate. The real displacement \(1\to1+d\), \(d=1-\beta\), uses only the nonnegative other-zero terms in the completed-L logarithmic derivative, so zero isolation and Deuring–Heilbronn repulsion are not load-bearing. The proof has been independently checked at the level of these identities and asymptotic inequalities; the quantitative uniform-in-\(t\) refinement is explicit in the manuscript, not a machine proof.

## 2. Primary-source firewall (checked 27 December 2026)

These references are boundary markers, not imported 2026 proof assumptions.

- Friedlander–Goldston–Iwaniec–Suriajaya, [Exceptional zeros and the Goldbach problem, JNT 2022](https://www.sciencedirect.com/science/article/abs/pii/S0022314X21002031): a weak Hardy–Littlewood–Goldbach hypothesis at **constant** singular-series scale already yields uniform logarithmic exclusion using zero repulsion. Round XIII has logarithmic exponent accuracy, not that constant lower bound.
- Tao–Teräväinen, [Hardy–Littlewood–Chowla in the presence of a Siegel zero, JLMS 2022](https://doi.org/10.1112/jlms.12663): Prop. 3.5 isolates exceptional-prime reciprocal sums, including (3.22), and goes much further than our elementary polynomial-scale scarcity. Conditional fixed-shift Chowla does not establish the moving-conductor, \(\omega\)-weighted, rare-event normalization used here.
- Matomäki–Merikoski, [Siegel Zeros, Twin Primes, Goldbach’s Conjecture, and Primes in Short Intervals, IMRN 2023](https://doi.org/10.1093/imrn/rnad069), Theorem 1.4: exceptional-character Goldbach bias with quantitative error. The main exceptional correction has different signs for odd/even characters when the conductor divides the target; the stronger classical Hardy–Littlewood representation hypotheses studied there are not interchangeable with UFZT's logarithmic-scale conclusion.
- [Jaskari–Sachpazis, 2025](https://doi.org/10.1017/S0305004125000271): fixed-shift correlation work in the Siegel-zero regime. Lemma 3.1 includes the large-scale exceptional-prime reciprocal bound, consistent with Section 4.1. It is not a moving-conductor rare-activity zero theorem.
- [The exceptional set of the Goldbach problem, arXiv:2607.27282](https://arxiv.org/abs/2607.27282), [journal version](https://link.springer.com/article/10.1007/s10476-026-00191-z): explicit major arcs and a sparse Hardy–Littlewood hypothesis that constrains exceptional zeros. This makes a generic Goldbach-to-Siegel announcement inappropriate; our specific contribution is a negative fugacity-to-periodic Dirichlet boundary reduction plus an independently quantified shrinking-width argument.
- [OpenAI October 1, 2026 uniform exclusion manuscript](https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026); [Banks, October 11, arXiv:2610.15483](https://arxiv.org/abs/2610.15483), reports \(0.003\) for large conductors, and for all \(q\ge3\) when combined with the cited computation; [Guo, arXiv:2610.30476](https://arxiv.org/abs/2610.30476), reports an unconditional explicit \(1/100\) in its abstract. These all claim stronger endpoints and use distinct arguments. Banks provides a detailed independent explicit account. We do not claim independent verification of their complete proofs/computation, nor use them in our conditional derivation. In particular, the old Siegel-zero question must not be represented as an untouched open Millennium-scale prize problem in December 2026.
- A current targeted search for zero geometry of the *joint shifted arithmetic factor-count polynomial*, periodic-weighted negative-activity recovery of Dirichlet L-values, and small-fugacity rare events did not identify the precise combination used here. This is a scoped search, not proof of world priority. The full related-work boundary of Round XIII is preserved.

## 3. Primorial and k-way stress verdict

The exact renormalized local factor has logarithmic correction \((\prod_i z_i-1-\sum_i(z_i-1))\log\log y\). This contains true order-\(k\) collision terms and can move the corner by \((\log y)^{k-1}\); it does not move a fixed-\(k\) local zero into the uniform tube. The \(p=2\) factor refutes a k-independent local width as \(k\to\infty\). None of these claims identifies an actual global arithmetic zero. 
The higher-way centered parity law is a stronger obstruction than a pairwise model: exact independence of all proper marginals and correct Gaussian bulk/real pressure can coexist with zeros at \(O(1/\log\log X)\). It demonstrates why the real theorem cannot replace the complex hypothesis. The next serious mathematical red-team target is a genuine arithmetic corner ratio for conductor/primorial shifts, not just a local factor calculation. All previous 13 finite verification scripts remain unchanged.

## 4. Independent second-front early-kill screen (no nominated fifth flagship)

Three avenues were tested rather than forcing a nomination.

### A. Scalar energy activity / quantum PCP

The direct UFZT analogy would be a complex tube for a low-energy partition polynomial, followed by continuation to a low-temperature or constant-energy-density corner. The canonical scalar spectrum, however, discards the local eigenbasis that encodes circuit resources. There is an elementary obstruction **even with local commuting Hamiltonians**. Let \(s_1,\ldots,s_r\) be independent commuting Pauli stabilizers on \(n\) qubits with \(-I\) not in the generated group, and let \(H=\sum (1-s_i)/2\). For each syndrome \(b\in\{0,1\}^r\), the joint projection is \(2^{-r}\prod_i(I+(-1)^{b_i}s_i)\); every nonidentity Pauli has trace zero, so its trace equals \(2^{n-r}\). Hence the complete energy generating polynomial is
\[
 \operatorname{Tr}z^H=2^{n-r}(1+z)^r.
\]
A Hamiltonian with single-qubit \(Z\)-checks on the first \(r\) qubits has exactly the same polynomial and a product ground state. On an ordinary square torus the independent star/plaquette checks of the toric code (drop one dependent star and plaquette) are bounded-locality, have the same polynomial, yet **no ground product state**: every edge qubit occurs in a retained \(X\)-check and a retained \(Z\)-check; a tensor product stabilized by either Pauli string must be an eigenvector of each corresponding one-qubit Pauli, which is impossible for both \(X,Z\). These models already separate a scalar energy polynomial from detecting product ground states. They do not establish any desired constant-density circuit lower bound for toric codes. Adding a spectator sector worsens the scalar ambiguity. A conjecture of general scalar nonvanishing cannot, on this evidence, provide a new circuit-complexity invariant. A local-operator-valued version would have to encode the geometry without encoding the entire Hamiltonian tautologically.

Current firewall: [Gap Amplification for Local Hamiltonians with Combinatorial Soundness, arXiv:2610.04952](https://arxiv.org/abs/2610.04952) reports a concrete locality-preserving amplification framework, not a general Quantum PCP solution; [Quantum PCPs: on Adaptivity, Multiple Provers and Reductions to Local Hamiltonians, Quantum 2025](https://quantum-journal.org/papers/q-2025-07-11-1791/) clarifies the distinct verifier and hardness formulations. We did not identify a canonical invariant whose positivity by itself gives a QMA-hard constant gap or robust superpolynomial state-preparation lower bound. In particular NLTS, geometric control length, entanglement measured across a single cut, and complexity of evaluating a partition function are not those conclusions.

### B. Boundary entropy and operator-algebra transport

For a pure tripartite state on region A, shell B and exterior C,
\(I(A:C)=S(A)+S(C)-S(B)\), and Araki–Lieb implies \(S(A)-S(C)\le S(B)\). Therefore
\[
 S(A)\le S(B)+I(A:C)/2.
\]
Uniform shell mutual-information decay to boundary order would imply an entropy area law, but is a familiar area-law strategy; it is not a new cross-continent century principle. More importantly [September 24, 2026 2D area-law manuscript](https://github.com/openai/math/tree/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026) reports a two-dimensional result, with [independent Lean formalization project](https://github.com/AxiomMath/AreaLaw2D). A separate [October 2026 Rényi counterexample, arXiv:2610.15199](https://arxiv.org/abs/2610.15199), reports uniformly gapped unique ground states with volume-law Rényi entropy for \(\alpha<1\) despite von Neumann area law and a gapped path to a product state. It directly warns against promoting uniform Schmidt-tail or all-Rényi area laws. We did not reconstruct these long current proofs; they are novelty and danger boundaries. No viable constant-energy-density extension or self-contained major reduction survives the four gates.

### C. Geometric flow singularities

A scalar positive monotone entropy is useful but not automatically a complete singularity invariant. For example, on flat tori the constant normalized density value of Perelman's W-functional at fixed scale depends on volume and dimension alone, not on the shape of the torus; these equal values do not classify the metric. This observation does **not** refute rigidity of the minimized entropy or the full flow. An operator-valued or scale-dependent spectral object would require a genuine gluing theorem across necks; the Round XII exact spectrum/energy counterexamples remain obstacles to a naive scalar approach. A general uniqueness proposal must also distinguish [Flower–Lee–Schulze, arXiv:2611.06814](https://arxiv.org/abs/2611.06814), which reports uniqueness with nonnegative sectional curvatures and scaling-invariant curvature bounds, and [Kim–Ozuch, arXiv:2611.00139](https://arxiv.org/abs/2611.00139), which reports dynamical stability and nontrivial blowdown topology in four-dimensional Ricci flow. No independent canonical reconstruction law with a self-contained major topological implication was isolated.

| Early-kill gate | A: scalar quantum partition | B: shell/transport | C: flow entropy |
|---|---|---|---|
| Abundance/easy countermodels | fails on independent stabilizer spectra | strong tail upgrades endangered by known counterexamples | many shapes share raw scalar test |
| Oscillation or trivial sectors | cannot distinguish local eigenbasis, spectators | decay may fail or require hard assumptions | scale/neck kernel effects remain |
| Nondegeneration | fails even at product vs entangled ground states | scalar entropy does not distinguish complexity | constant-density functional degenerates |
| New canonical century program + major reduction | no Quantum PCP or strong circuit reduction | familiar route, current results ahead | no new global classification theorem |

**Decision:** No placeholder conjecture is added. Round XIV improves the existing UFZT flagship and its falsification discipline. The four existing candidates remain ranked UFZT, QLPE, CSSC, JASR. No SSS+ upgrade based on an implication weaker than the current reported 2026 uniform exclusion result.

## 5. Post-proof research program

1. **Additive-to-multiplicative transfer:** classify which signed positive-support activities enforce quantitative access to twisted L-values and when exact endpoint constants become available. Develop analogues for higher-degree polynomial patterns, Hecke families, and arithmetic progressions with two independent height/length parameters, testing new local obstructions rather than assuming them.
2. **Complex divisor and parity geometry:** map the low-fugacity scaled zero process, genuine multiway parity cumulants and near-corner mixed coefficients. The exact local primorial drift should be removed as a deterministic renormalization before seeking global Lee–Yang-type phase boundaries.
3. **Rare-event arithmetic statistics:** establish constant-factor Hardy–Littlewood normalization or find its precise gap from uniform complex nonvanishing. Classify the range of factor-count coefficients controlled by analyticity, and the effect of ramified/small primes on limiting rare-event laws.

These programs survive an eventual proof of ordinary prime-pattern conjectures or the already reported exclusion of Siegel zeros, but are research directions, not established hundred-year forecasts. This is a more concrete reason to keep UFZT first in the provisional priority list than a grade escalation.
