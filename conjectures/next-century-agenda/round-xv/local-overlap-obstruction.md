# Local quantum overlap zeros can be classical: a constant-depth realization theorem

**Round XV, original explicit obstruction.** Round XIV showed that global scalar energy spectra cannot even detect existence of a product ground state. This round tests a much stronger locality-sensitive object, the full multivariate single-site overlap polynomial. The result is a decisive no-go for using zero pinching alone as a quantum circuit-depth or Quantum PCP witness; it is not a theorem ruling out all locality-sensitive invariants.

## 1. Exact LDPC weight enumerators in a trivial gapped phase

Let \(B\) be an \(r\times n\) binary matrix with row and column Hamming weights bounded by a fixed \(\Delta\). Use \(r\) check qubits and \(n\) variable qubits, with locality graph the bipartite incidence graph of \(B\). For a graph \(G\), take \(B\) to be its vertex-edge incidence matrix (over \(\mathbb F_2\)). Consider the state
\[
 |\psi_B\rangle=2^{-r/2}\sum_{x\in\mathbb F_2^r}|x\rangle_A|B^\top x\rangle_E.
\]
It is prepared exactly from \(|+\rangle^{\otimes r}|0\rangle^{\otimes n}\) by CNOTs with controls on checks and targets on every incident variable. The incidence bipartite graph has degree at most \(\Delta\); a greedy edge-coloring uses at most \(2\Delta-1\) colors, or König's theorem uses \(\Delta\). Each color is a disjoint gate layer. Thus the circuit has uniformly bounded depth and range one in the prescribed locality graph. For grid graphs, check and edge qubits may be placed at vertices and edge midpoints, so this is also a fixed-dimensional geometrically local circuit.

Let \(U_B\) denote this circuit. The Hamiltonian
\[
 H_B=U_B\left(\sum_{v=1}^r\frac{I-X_v}{2}
                  +\sum_{e=1}^n\frac{I-Z_e}{2}\right)U_B^\dagger
\]
has commuting-projector terms, exactly the product spectrum (gap 1), a unique ground state \(\psi_B\), and bounded-degree, bounded-support local interactions. Explicitly, \(X_v\) becomes \(X_v\prod_{e:B_{ve}=1} X_e\), and \(Z_e\) becomes \(Z_e\prod_{v:B_{ve}=1} Z_v\), so each term stays within one incidence neighborhood. The product reference and this state are in the same finite-depth trivial phase.

On the variable qubits apply diagonal local factors \(I+t_e Z_e\). The exact **multivariate** overlap polynomial is
\[
 \begin{aligned}
 Z_B(\mathbf t)
 &=\langle\psi_B|\prod_{e=1}^n (I+t_e Z_e)|\psi_B\rangle\\
 &=2^{-r}\sum_{x\in\mathbb F_2^r}\prod_{e=1}^n(1+t_e(-1)^{(B^\top x)_e})\\
 &=\boxed{\sum_{f\in\ker_{\mathbb F_2} B}\prod_{e:f_e=1}t_e}.
 \end{aligned}
\]
The final identity follows by expansion over \(f\) and the exact orthogonality \(2^{-r}\sum_x(-1)^{x^\top Bf}=\mathbf1_{Bf=0}\). Thus **the complete weight enumerator in its individual-site variables of any binary sparse parity-check code is realized by a constant-depth state with a unique gapped local parent**. Here weight enumerator means the sum over codewords with each nonzero coordinate marked by its own indeterminate (not the usual symmetric two-variable homogenization). No high-depth encoding or hidden nonlocal unitary is used.

In particular on a simple graph cycle of length \(L\), \(\ker B=\{0,\mathbf1\}\), so
\[
 Z_B(\mathbf t)=1+\prod_{i=1}^L t_i,\qquad
 Z_B(t,\ldots,t)=1+t^L.
\]
The roots \(e^{i\pi/L}\) approach the positive physical point 1 at distance \(O(1/L)\). This defeats a universal fixed complex tube for **even short-depth**, unique, uniformly gapped, local states. If the full-field polynomial includes both check and variable qubits, set the check field variables to zero, obtaining exactly this restriction at points arbitrarily near its physical cube. Thus the obstruction is not an artifact of omitting the check qubits from the full variable space. Each variable one-site expectation is zero (for a graph without loops here), so dividing out trivial one-site factors does not remove the pinch.

On a square graph, the same polynomial is the even-subgraph sum of the ferromagnetic Ising model. For \(\beta\ge0,t=\tanh\beta\), the classical high-temperature expansion, proved by writing \(e^{\beta s_us_v}=\cosh\beta(1+t s_us_v)\) and summing independent spins, gives
\[
 Z_{\rm Ising,G}(\beta)=2^{|V|}(\cosh\beta)^{|E|}Z_B(t).
\]
The classical square-lattice Ising pressure is nonanalytic at \(\beta_c=\tfrac12\log(1+\sqrt2)\) (Onsager's established result), i.e. \(t_c=\sqrt2-1\) in the interior of \([0,1]\). This gives an additional interior pinching consequence: if there were a disk of fixed radius about \(t_c\) free of zeros for all sufficiently large finite square grids, choose \(\log Z_B\) there real at the center. The volume-normalized real part is bounded above on a smaller disk by positivity and \(Z_B(|t|)\le(1+|t|)^{|E|}\); the center real value is bounded both above and below. The half-plane Schwarz lemma gives locally uniform boundedness of these logarithms, and Montel yields an analytic limit agreeing on real points with the limiting pressure after subtracting the elementary analytic spin and cosh factors. This contradicts Onsager nonanalyticity. Thus a subsequence has zeros tending to \(t_c\) even though the quantum preparation depth and gap are independent of size. We use the classical Ising criticality theorem, not a new Fisher-zero location formula.

## 2. Edge marginals and exact topological comparison

### 2.1 Two trivial phases, same every proper field subset

For the cycle incidence \(B\), the reduced variable-qubit state of \(\psi_B\) is diagonal and uniform on the even-parity strings (each such string has two preimages). Every proper subset of the cycle's \(L\) variable qubits is therefore **exactly** maximally mixed. Compare a product of Bell pairs pairing each cycle edge with its adjacent vertex, a depth-two preparation and a unique gapped commuting local parent by conjugation of the product Hamiltonian. Its variable reduced state is fully maximally mixed. Thus all proper variable-qubit marginals, including those of size \(L-1\), coincide between these two short-depth states. Their multivariate overlaps on the field-carrying qubits, however, are respectively \(1+\prod_e t_e\) and 1. This demonstrates a failure of inference from every proper field marginal, not simply from pairwise correlations. Vertex-edge marginals of the two full states need not agree.

### 2.2 The same complete edge overlap as toric code

Take a connected graph embedded as a cellulation of the sphere, with growing simple contractible cycles and bounded degree and face size (for instance grids patched on a sphere). Let \(B\) be its incidence matrix. The toric-code CSS state on the edges is
\[
 |C\rangle=|C|^{-1/2}\sum_{c\in C}|c\rangle,\qquad C=\operatorname{im}B^\top.
\]
The star \(X\)-checks translate \(C\) by its generators; the face \(Z\)-checks have parity zero on every cut. Hence the state is stabilized by all. The stars have rank \(|V|-1\), the face boundaries have rank \(|F|-1\), and the two Pauli types have independent constraints. On the sphere Euler's relation gives their sum \(|E|\), so the commuting-projector toric code has unique ground state and uniform positive gap. The cut state is that ground state. (One may alternatively take a simply connected disk with the appropriate boundary checks.) Its edge-diagonal local overlap is the average over **the same** uniform cut distribution as in the variable marginal above. Thus it equals \(Z_B(\mathbf t)\) for **all** complex edge fields, not only for the diagonal specialization or a cycle. On a simple contractible loop the full loop Pauli is a product of face checks and has expectation 1; any nonempty proper loop subset has an endpoint and anticommutes with a star, yielding the same exact \(1+t^L\).

The short-depth graph realization has extra nearby check qubits and a different full state; its *field-restricted edge data* agrees exactly. This comparison is not a claim of a shallow local unitary disentangling a pure topological ground state. It identifies the loss of information caused by a single-axis field generating function, even after fixing geometric locality.

### 2.3 Even all-sites fixed-axis data can be flat after an onsite change of basis

There is an even more direct caution about the field axis. For any binary linear code \(C\subset\mathbb F_2^N\) of rank \(r\), choose an information set (an invertible minor of a generator matrix) and order its coordinates first. Then \(C=\{(u,Au):u\in\mathbb F_2^r\}\) for a binary matrix \(A\). Apply a Hadamard to every coordinate in the complement to its pure code state:
\[
 (I\otimes H^{\otimes(N-r)})|C\rangle
 =2^{-N/2}\sum_{u,v}(-1)^{v^\top Au}|u,v\rangle .
\]
The resulting computational-basis probability is uniform **on every bit string**. It has multivariate overlap \(\langle\prod_{j=1}^N(I+t_j Z_j)\rangle=1\), identical to the product \(|+\rangle^{\otimes N}\), for all complex local \(Z\) fields on all \(N\) qubits. The ordering of the information set is notation only; the Hadamards are onsite in the original geometry. Conjugating the toric-code Hamiltonian by these Hadamards preserves locality, commutativity, gap and phase up to depth one. Thus one fixed measurement axis can hide its information even without introducing spectator qubits. A tomographically complete family of all local Pauli axes is strictly richer, but one cannot deduce a depth lower bound merely from the occurrence of zeros in any of its restrictions, by Section 1.

## 3. Consequences for the second-front strategy

- Nonlocal-unitary invariant global spectra were already blind in Round XIV. Binding a single-site factorization and retaining all multivariate coefficients is **still** insufficient if the object does not control hidden local registers or measurement axes.
- Zero pinching is not a sufficient witness of large circuit depth, nontrivial phase, NLTS or Quantum PCP. Even an interior thermodynamic pinch can be generated by a constant-depth graph-incidence circuit. It cannot certify computational hardness of preparing the state. Nor does absence of fixed-axis zeros certify triviality (the onsite basis example has identically nonzero polynomial).
- Tensoring with arbitrary uncoupled spectator sectors preserves these examples by multiplicative restriction. Quotienting by all finite-depth circuits would need a new non-tautological, explicitly local and efficiently specified invariant; no such candidate with a rigorous major hardness reduction was identified.
- No result here rules out a properly normalized noncommutative multi-axis, energy-conditioned operator-algebra invariant with additional soundness hypotheses. It rules out the proposed shortcut of interpreting zeros or real-pressure singularities themselves as a quantum complexity obstruction. Quantum PCP concerns complexity of approximation with a constant promise ratio; to deduce it one still needs an actual hardness-preserving reduction, not just a distinction between two states.

This is a stronger early-kill than a global spectral degeneracy or a toric-code-only loop example. The central construction is elementary binary linear algebra and a bounded-depth local circuit; the interior-criticality refinement uses established classical Ising analysis. The [audit](audit.md) records the other screened directions. In keeping with the repository's rule, this supporting obstruction is **not** an independent SSS* or SSS+ conjecture.
