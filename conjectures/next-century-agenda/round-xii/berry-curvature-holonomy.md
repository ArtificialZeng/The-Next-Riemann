# Projective curvature and control-length rigidity of protected quantum bands

**Original derivation, 27 December 2026.** A positive theorem for perturbations of check-sound stabilizer LDPC codes, using and explicitly extending the published Yin–Lucas stability estimates. Not a Quantum PCP implication, not a circuit lower bound, not a new SSS* nomination. Independent peer review is still needed.

## 1. Canonical object and quantitative law

Let \(H_0=\sum_a (1-S_a)/2\) be a commuting Pauli-check Hamiltonian with ground projector \(P_0\), distance \(d\), bounded check weight and incidence, \(N\) qubits and energies in nonnegative integers (a constant gap normalization can be absorbed into constants). Let \(V,A,B\) be sums of terms supported on at most \(k\) qubits, with norm \(\|A\|_{\rm loc}=\sup_i\sum_{X\ni i}\|A_X\|\); spatial connectedness is not required. Scalar terms can be discarded. Set \(P(V)\) to the spectral projector of the band continued from \(P_0\). Its Kato curvature and traceless part are
\[
 F_V(A,B)=P(V)[\partial_A P(V),\partial_B P(V)]P(V),\qquad
 F_V^0=F_V-\frac{\operatorname{Tr}F_V}{\operatorname{rank}P_0}P(V).
\]
This is a natural endomorphism of the band; tensoring an independently varying rank-one isolated band adds only a scalar curvature. A gapless spectator need not possess an isolated joint band and is not covered.

**Theorem 1 (protected projective curvature).** Assume the uniform check-soundness and graph-growth condition (B25), distance \(d_s=\min(d,d_c)\ge c_d\log N\), and bounded incidence hypotheses of Yin–Lucas, PRX Quantum 6, 030329 (2025), with constants uniform in \(N\). For each fixed \(R>1\) and fixed \(k\), there are \(\epsilon_R,C_R>0\) such that, for sufficiently large \(N\), all Hermitian \(k\)-body perturbations \(\|V\|_{\rm loc}\le\epsilon_R\) and Hermitian \(k\)-body tangents satisfy
\[
 \|F^0_V(A,B)\|\le C_R N^2\|A\|_{\rm loc}\|B\|_{\rm loc}\,R^{-r_0},
 \qquad r_0=\max(0,\lceil d/k\rceil-2).
\]
The same conclusion holds for graph-local stable TQO-II LDPC perturbations in the small weighted-norm class of De Roeck et al. (2025), by their complex stability theorem; fixed-body tangents need not be graph connected. The first assertion is not a claim for arbitrary stabilizer codes without soundness.

### 2. Selection rule at the unperturbed band

Work in complex parameters and take the analytic Riesz projector near zero. On the reference code use \(S=P_0 P P_0|_{\operatorname{ran}P_0}\), \(W=P P_0 S^{-1/2}\), \(W^\sharp=S^{-1/2}P_0P\), with analytic binomial expansion near \(S=I\). Then \(W^\sharp W=I\), \(WW^\sharp=P\), and \(W^\sharp=W^*\) for real Hermitian parameters.

Every coefficient of order \(t\) in \(W^\sharp[\partial_A P(wV),\partial_B P(wV)]W\) has \(t\) copies of \(V\), one \(A\), one \(B\), and intervening unperturbed resolvents or ground projections. This follows from the Neumann series and the binomial series for \(S^{-1/2}\); factors of \(S-I\) also have positive perturbative order. Expand the perturbations in Pauli strings. A Pauli maps a fixed syndrome subspace into a fixed syndrome subspace and every unperturbed resolvent acts by a scalar there. In a string starting and ending in the code, compression is thus scalar times the compression of the product of Pauli strings. The latter has support at most \(k(t+2)\); if this is below \(d\), code error detection makes it scalar on the code. In products of compressed factors the same argument applies factor by factor since each uses at most the total weight. Thus the trace-free curvature has a zero of order at least \(r_0\) at \(w=0\), including in the ambient matrix representation \(W(\cdot)W^\sharp\). No choice of frame enters this vanishing order.

For comparison, without any soundness assumption the same reasoning proves an elementary global-norm estimate. If the gap is \(\Delta>0\), \(\|V\|\le\Delta/16\), use the contour \(|z|=\Delta/2\) for \(\|wV\|\le\Delta/8\). The resolvent norm is at most \(8/(3\Delta)\), \(\|P-P_0\|\le1/3\), \(\|P\|\le4/3\), \(\|S^{-1/2}\|\le\sqrt{3/2}\), \(\|\partial_A P\|\le32\|A\|/(9\Delta)\). These imply the pulled-back trace-free curvature has norm at most \(136\Delta^{-2}\|A\|\|B\|\) by the commutator estimate. Cauchy's coefficient bound on radius \(\Delta/(8\|V\|)\ge2\) and the zero order give
\[
 \|F_V^0(A,B)\|\le272\Delta^{-2}\|A\|\|B\|
 (8\|V\|/\Delta)^{r_0}.
\]
At \(V=0\) interpret the zero power as one. The global ball alone is far too small for an extensive perturbation.

### 3. Complex polynomially-bounded dressing on the extensive ball

We supply the needed extension of the real stability proof rather than assuming a real spectral gap grants a uniform complex analytic disk. The base estimates are from [Yin–Lucas, Appendix C](https://arxiv.org/pdf/2411.01002), published [PRX Quantum 6, 030329 (2025)](https://doi.org/10.1103/361k-nj4b). We use their definitions of strongly supported syndrome-labelled terms (A12–15), norm \(\|O\|_\kappa=\sup_i\sum_{S\ni i,s}\|O_{S,s}\|e^{\kappa|S|}\), check-soundness, B25, and the fixed-radius estimates C30–C47. This is a derivation from a published analytic theorem and its lemmas, not an independent proof of all underlying check-soundness estimates. For fixed-body terms the stronger norm is at most \(C_{k,\kappa}\|O\|_{\rm loc}\): Pauli expansion has at most \(4^k\) summands per term and strong support can be expanded to include each anticommuting check, increasing size and incidence by bounded factors.

Use the published schedules \(\kappa_m\ge\kappa_1/2\), \(\delta_m=\kappa_m-\kappa_{m+1}\ge\kappa_1/(6m^2)\), with \(\kappa_1>2/c_d\) satisfying the required B25. Choose \(0<\lambda<1-2/(c_d\kappa_1)\), and use a second schedule \(\kappa'_m=\lambda\kappa_m\) for tails and dressed observables. The initial weighted-norm bound \(\eta\) for \(wV\) on \(|w|\le R\) can be arbitrarily small by reducing \(\epsilon_R\).

The block-diagonalization splits \(H_m=H_0+D_m+V_m+E_m\), with \(D_m\) locally block diagonal, \(V_m\) the small active perturbation, \(E_m\) the large-label remainder. All retained terms in \(D_m,V_m\) have strong support size below \(d_s\). At each step use the C15 generator
\[
 A_{S,s}=P_S V_{S,s}(1-P_S)H_S^{-1}
       -H_S^{-1}(1-P_S)V_{S,s}P_S
\]
(the inverse is on the positive subspace). Replace the unitary conjugation by the similarity \(\exp(-\operatorname{ad} A_m)\). The block maps C9–15 are linear and the off-diagonal norm is the maximum of the two off-diagonal block norms, independent of Hermiticity. A strong label is preserved by adjoint; multiplication uses union support and XOR syndrome (C74). All norm estimates use the labelled decompositions; terms are not reassigned to smaller labels.

Here are the three places where Hermiticity might otherwise enter, and their replacements.

* **Improved off-diagonal bound (C31).** The forward cancellation in C81–83 uses scalar local ground compression of \(D\) and local block diagonality, not that the scalar is real. Both \((D-c)P_{\rm ext}\) and \(P_{\rm ext}(D-c)\) vanish on the indicated local ground blocks. Apply the same argument to \(D^*, A^*=-A(V^*)\) to obtain the reverse cancellation. At C84 both off-diagonal blocks have the same \(|s|\) denominator estimate (use the adjoint for the other block). Their maximum bounds the off-diagonal operator. Thus C85–87 and the scalar support sums remain valid for complex operators.
* **Conjugation and discarded labels.** C30 gives \(\|[A,O]\|_{\kappa'}\le 2\|A\|_\kappa\|O\|_\kappa/(\kappa-\kappa')\). Iterating along \(\ell\) equal radius decrements bounds \(\|\operatorname{ad}_A^\ell O\|_{\kappa'}\le(2\ell\|A\|_\kappa/(\kappa-\kappa'))^\ell\|O\|_\kappa\). Since \(\ell!\ge(\ell/e)^\ell\), for \(2e\|A\|_\kappa/(\kappa-\kappa')\le1/2\) the conjugation difference and twice its integrated version are bounded by \(4e\|A\|_\kappa\|O\|_\kappa/(\kappa-\kappa')\). This also replaces the cluster estimate if desired; numerical constants in the C37–43 scalar recurrences can be enlarged. The C46–47 induction now uses only these norm inequalities and C31, giving \(\|A_m\|_{\kappa_m}\le\eta q^{m-1}\), \(q=c_{\rm iter}\eta\le1/4\), bounded \(\|D_m\|_{\kappa_m}=O(\eta)\), and untruncated next active term \(\|V'_{m+1}\|_{\kappa_{m+1}}\le C\eta q^m/\delta_m\), with larger fixed constants and smaller \(\eta\) if necessary (the induction is precisely the scalar induction C46–47, not a new assumption). The real unitary estimate C48 for \(E\) is replaced as follows. Propagate \(E_m\) by the same similarities in radii \(\kappa'_m\) and inject only the large-label terms of \(V'_{m+1}\). Each propagation costs at most \(1+C\eta q^{m-1}/(\lambda\delta_m)\); their product is bounded by \(\exp(C_\lambda\eta)\). The injected norm is at most
\[
 e^{-(1-\lambda)\kappa_{m+1}d_s} C\eta q^m/\delta_m .
\]
 Summing (including \(E_1\)) gives \(\|E_m\|_{\kappa'_m}\le C_\lambda\eta e^{-(1-\lambda)\kappa_1 d_s/2}\). The operator norm is bounded by \(N\) times this norm. The exponent was chosen strictly greater than \(1/c_d\), so the global error tends to zero. Fix a truncation order proportional to \(d_s\) (with a sufficiently large constant) using the uniform upper bound on \(q\), not a parameter-dependent stopping rule. The active residual also tends to zero in global norm. Exactly the same weak-radius propagation applied to any labelled observable \(O\) gives \(\|U^{-1}OU\|\le C N\|O\|_{\kappa'_1}\) for the accumulated similarity \(U\), with orientation chosen to send the original Hamiltonian to the dressed one.
* **Relative bound (C93–95).** Write \(D_0=D-cI\), with \(c\) the scalar on the reference ground space. Let \(P_s\) be total syndrome projections, \(B_{t,s}=\|P_t D_0 P_s\|\). C93–94 are column norm bounds \(\sum_t B_{t,s}\le h |s|\), \(\sum_t |t\triangle s|B_{t,s}\le h'|s|\) with \(h,h'=O(\eta)\). They use support and local scalar compression; apply them also to the adjoint to get row bound \(\sum_s B_{t,s}\le h |t|\). Then
\[
 \|D_0\psi\|^2\le\sum_t(\sum_s B_{t,s}\|\psi_s\|)^2
 \le h\sum_s\|\psi_s\|^2\sum_t |t|B_{t,s}
 \le h(h+h')\sum_s |s|^2\|\psi_s\|^2 .
\]
 Since \(|s|\) is the energy (or bounded by it), this is a relative bound by \(H_0\), uniformly in complex \(w\). Both ground blocks decouple.

Consequently \(U^{-1}H(w)U=H_0+c(w)I+D_0(w)+E(w)\), with relative bound \(O(\eta)\) and \(\|E(w)\|=o(1)\), uniformly on the disk. The scalar shift is analytic by the fixed-cutoff construction. For \(z=c(w)+\zeta\), \(|\zeta|=1/2\), \(\|D_0(\zeta-H_0)^{-1}\|\le C\eta\), and the residual contribution is \(o(1)\). The Neumann argument gives a uniform dressed resolvent bound and rank preservation (deform the residual and relative term to zero). For real \(w\), this is the original protected spectral band. Riesz contours may vary locally with the scalar shift; the projector and directional derivatives are holomorphic, since locally the contour may be held fixed. The same argument for the De Roeck et al. graph-local class uses their published complex theorem (Theorem 3, equations 80–88 and dressed local observables in Theorem 2); disconnected fixed-body tangents decompose into products of bounded dressed single-site Paulis.

Conjugate the Riesz formula for each derivative by the similarity at that fixed \(w\). The dressed tangent norms are \(O(N\|A\|_{\rm loc})\) and \(O(N\|B\|_{\rm loc})\); no derivative of the similarity is taken. It follows that
\[
 \|U^{-1} F^0(w) U\|\le M=C_R N^2\|A\|_{\rm loc}\|B\|_{\rm loc}.
\]
This pointwise norm bound requires neither a bounded condition number of \(U\) nor a globally chosen unitary frame. The complex shift does not change the band geometry.

### 4. Trace-power Cauchy argument

For each positive integer \(m\), \(g_m(w)=\operatorname{Tr}((F^0(w))^{2m})\) is holomorphic and has a zero of order at least \(2mr_0\). The similarity estimate bounds its absolute value by \(r M^{2m}\), \(r=\operatorname{rank}P_0\), because the curvature acts on the \(r\)-dimensional dressed range (the operator norm is bounded on that range with its ambient Hilbert norm). By the maximum modulus principle applied to \(g_m(w)/w^{2mr_0}\), \(|g_m(1)|\le rM^{2m}R^{-2mr_0}\). At the real point \(w=1\), the trace-free curvature is anti-Hermitian, so \(|g_m(1)|=\sum_j|\lambda_j|^{2m}\ge\|F^0(1)\|^{2m}\). Taking \(2m\)-th roots and \(m\to\infty\) proves Theorem 1.

### 5. Exact implication: geometric control cost

**Theorem 2.** For a piecewise smooth closed perturbation path based at zero in the convex ball of radius \(\epsilon_R\), let \(\ell=\int\|\dot V\|_{\rm loc}\,dt\) and let \(G\) be band Kato holonomy. If \(\inf_\theta\|G-e^{i\theta}I\|\ge\delta>0\), then
\[
 \ell\ge \frac{2\delta R^{r_0}}{\epsilon_R C_R N^2}.
\]
Proof: choose radial parallel-transport gauge, so \(V^i a_i(V)=0\). Contract the curvature formula with the radial vector; the commutator term vanishes, and differentiation of the gauge condition gives \(\frac{d}{dt}(t a_j(tV))=t V^i F_{ij}(tV)\). In this frame \(a_V(\dot V)=\int_0^1 t F_{tV}(V,\dot V)\,dt\). Trace-free curvature therefore bounds the trace-free connection by \(\epsilon_R C_R N^2 R^{-r_0}\|\dot V\|_{\rm loc}/2\). Removing the scalar phase from the unitary parallel-transport equation and integrating its norm gives the asserted lower bound. This uses neither a gate synthesis assumption nor an external complexity theorem. When \(d/\log N\to\infty\), cost is exponential in \(d/k\) up to the displayed polynomial factor; when \(d\ge c_d\log N\), selecting a sufficiently large fixed \(R\) produces any prescribed power of \(N\) at a correspondingly smaller fixed perturbation radius.

This is a lower bound for **geometric holonomy length in a fixed weak ball**. It does not bound arbitrary time-dependent dynamical evolution, circuits that leave the ball, transversal gates with finite large angles, or low-energy states of general Hamiltonians.

## 6. Nondegenerate exact calibrations and barriers

**Toric code winding model.** Take a square toric stabilizer code, minimal noncontractible simple cycle of length \(d\) and \(Z_1,\ldots,Z_d\) along it. The logical Pauli \(Z_\gamma=\prod_i Z_i\) has trace zero. Perturb \(H(h)=H_0-\sum_{i<d}h_i Z_i\), with small \(h\). The open path produces distinct syndromes for subsets \(S\subset[d-1]\), so the direct sum of \(Z_S\operatorname{ran}P_0\) is isometric to code tensor a binary register. On this invariant subspace the Hamiltonian is identity on code times the matrix with diagonal \(E_S=2\,\#\text{runs}(S)\), off-diagonal \(-h_i\) for flip \(i\); the isolated ground band lies here by continuity. Choose its real normalized positive-near-zero ground vector \(\psi(h)\), \(\psi_\varnothing=1+O(\|h\|^2)\). Analytic perturbation and the bit-flip sign symmetries give
\[
 \psi_S=c_S\prod_{i\in S}h_i+\text{higher total degree},\quad
 c_\varnothing=1,\qquad c_S=\frac{\sum_{i\in S} c_{S\setminus i}}{E_S}>0 .
\]
Indeed the eigenvector equation at the lowest degree reduces to this recurrence; upward transitions contribute only at higher degree. The isometric frame \(W=\sum_S\psi_S Z_S P_0\) has \(W^*dW=0\). For \(Q=Z_d=Z_\gamma\prod_{i<d}Z_i\), 
\[
 W^*QW=f(h)Z_\gamma,\quad
 f=\sum_S\psi_S\psi_{S^c}=C\prod_{i<d}h_i+\text{higher degree},\quad C=\sum_S c_Sc_{S^c}>0 .
\]
Conjugate \(H(h)\) by \(e^{-itQ}\). Its \(t\)-tangent at zero is \(B=i[H_0,Q]\), a bounded-weight local operator (only adjacent star checks contribute). The frame \(e^{-itQ}W\) has connection \(a_t=-ifZ_\gamma,a_h=0\); hence \(F^0_{h_j,t}=-i(\partial_{h_j}f)Z_\gamma\), with nonzero leading degree \(d-2\). Exact projective flatness is false even for this topological code. The degree is not claimed sharp for every generic fixed \(k\) in Theorem 1. The same independent-cycle construction works on a rectangular torus of unequal lengths, with the chosen logical cycle length in the recurrence, not necessarily the shorter distance.

**Unencoded two-qubit band.** \(H_0=I\otimes(1-Z)/2\), \(A=I\otimes X\), \(B=Z\otimes Y\). Then \(\partial_A P=-I\otimes X,\partial_B P=-Z\otimes Y\) at zero, giving \(F^0=2iZ\) on the logical qubit. Tensoring any rank-one spectator changes no projective curvature, so the effect cannot be removed by scalar normalization. This is a second exact, non-scalar calibration, with low distance rather than protection.

**Small-angle transversal rigidity, independent proof.** Suppose any frustration-free positive \(k\)-local Hamiltonian has an error-detecting code with distance \(>1\). If a product \(U=\bigotimes_i e^{ia_i}\) preserves the code and each \(\|a_i\|<\pi/k\) after removal of local phases, then it acts as scalar on code. Let \(\rho=P_0/r\). On each local check support \(S\), invariance implies \([\rho_S,U_S]=0\). Since \(\|\sum_{i\in S}a_i\|<\pi\), the principal logarithm recovers that sum, hence \(\rho_S\) is invariant under \(U_{t,S}\) for every real \(t\). Positivity and frustration freedom imply \(\operatorname{Tr}(H_0 U_t\rho U_t^*)=0\); therefore every \(U_t\) preserves code. Its generator compresses to a scalar by single-site error detection; so does \(U\). For disjoint blocks of size less than distance, replace the angle bound by \(\pi\) divided by the maximum number of blocks meeting a check. This is not a statement about finite-depth circuits built from overlapping gates.

**Real gap alone is insufficient for the complex argument.** The matrix \(Z+NwX\) has real gap at least 2 for all real \(w\), but complex exceptional points \(w=\pm i/N\); this rules out inferring a fixed complex disk solely from real-axis gaps. This is a generic analytic counterexample, not a counterexample under the code hypotheses. The explicit complex extension in section 3 is essential.

## 7. Century program and limits

The positive theorem suggests three concrete investigations: (i) classify the leading non-scalar jet by logical Pauli support, syndrome paths and their cancellations, distinguishing topology from code presentations; (ii) optimize geometric logical controls and identify sharp cost exponents by matching winding-loop constructions; (iii) identify analogous estimates for non-Pauli quantum phases, using local approximate error detection and analytic dressing, with possible extensions to continuum band bundles. These are independent questions remaining even if the present theorem is instantly formalized.

Four early-kill gates: tensor spectators of rank one pass exactly; uncontrolled gapless sectors fail the isolated-band assumption; topological winding makes the curvature nonzero, defeating exact-flatness but not the quantitative estimate; the major-complexity implication fails. Specifically, if a code detects every weight-\(k\) error, compression of any \(k\)-local Hamiltonian to code is scalar, so simply encoding a Quantum PCP instance into a distance \(>k\) band cannot preserve its noncommuting logical constraints. Holonomy length is not a low-energy circuit lower bound. This is why the broad quantum flagship proposal is **not admitted**. A general extension beyond check soundness would have to establish controlled complex dressing or a wholly different real-variable substitute, not merely name a stable phase.

### Literature firewall

* [Yin and Lucas (2025 paper, arXiv:2411.01002)](https://arxiv.org/abs/2411.01002), published PRX Quantum 6, 030329. The real local stability and soundness estimates precede this work; section 3 spells out the complex extension.
* [De Roeck et al., PRX Quantum 6, 030330 (2025)](https://www.osti.gov/servlets/purl/2999739), gives complex graph-local stability and dressed observables. No novelty claim for these base results.
* [2026 locality-preserving quantum gap amplification](https://arxiv.org/abs/2610.04952) is not by itself a Hamiltonian energy-gap plus constant-alphabet Quantum PCP theorem; [2026 subexponential approximation](https://arxiv.org/abs/2612.15446), [NLTM](https://arxiv.org/abs/2609.40220), and [transversal qLDPC logical gates](https://arxiv.org/abs/2612.41411) are close frontier work but are not used as theorems in the reduction. [Small-angle/action constraints](https://arxiv.org/abs/2612.16341) are adjacent; our principal-log argument is given independently. No assertion of priority over all 2026 work is made.
* Most dangerous technical falsifier: an overlooked use of Hermiticity in the published C31 or C46–47 induction, or loss of the strong-support labels in the complex iteration. The weaker-radius propagation and adjoint Schur bound isolate these precise proof obligations. Independent expert scrutiny should begin there. The elementary global-norm theorem, toric model, and graph-local corollary persist independently.

**Status:** proved derivations under stated hypotheses; positive research contribution, provisional S-track/A+ ambition only, no SSS* or SSS+ nomination.
