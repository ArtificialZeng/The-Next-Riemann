# 09 · How much coherence can survive local dephasing?

[Whole-string recovery lemma](entropy-to-error.md) · [Spectral trace-norm bound](spectral-smoothing.md) · [Finite-block obstruction theorem](finite-obstruction.md) · [Quantum-memory & qubit extension](local-entropy-duality.md) · [Delsarte–Rényi LP bounds](local-entropy-bounds.md) · [Interval certificates](verify_04.txt) · [Adversarial selection archive](../s-tier-arena/reviews/ACCEPTANCE-04.md) · [中文综述](README.md)

**Proposed conjecture, 18 December 2026.** The main upper bound below is open. The lower bound, the two finite-length channel identities, the non-uniform recovery lemma, the spectral smoothing regime, and the finite-block greedy obstruction theorem are proof drafts accompanied by interval and regression checks. No claim of priority or external peer review is made.

Suppose an environment can already distinguish, without error, any two binary configurations of length $n$ that differ in fewer than $d = \lceil \delta n \rceil$ coordinates. Now let each coordinate independently leak a small amount of phase information at flip probability $p$. Across all quantum states compatible with that short-distance zero band, how much coherence per bit—or how much quantum channel capacity—can still survive?

The proposal predicts a single closed curve with no auxiliary structural parameters,

$$
\big[1 - h(\delta) - h(p)\big]_+ ,
$$

where $h(u) = -u\log_2 u - (1-u)\log_2(1-u)$ is the binary entropy function. At $p = 0$ on uniform code superpositions, the upper bound reduces to the binary Gilbert–Varshamov rate conjecture. Across $p > 0$ and general positive semidefinite matrices, the same curve predicts the minimum Shannon entropy and sharp noisy smoothing threshold of $(\lceil \delta n\rceil - 1)$-wise independent distributions, the asymptotic orthogonal rank of forbidden-distance Hamming graphs, and the maximum quantum capacity of distance-gapped Schur multiplier channels.

## Precise statement

Fix $0 < \delta < 1/2$, $0 \le p \le 1/2$, and set $\Omega_n = \{0,1\}^n$, $d = \lceil \delta n \rceil$. All logarithms and entropies are in base two. Let $\mathscr R_{n,d}$ denote the set of complex positive semidefinite matrices $R \succeq 0$ indexed by $\Omega_n \times \Omega_n$ satisfying

$$
\operatorname{Tr} R = 1, \qquad R_{xy} = 0 \quad \text{whenever } 0 < d_H(x,y) < d .
$$

Write $D(R)$ for the diagonal matrix retaining only $R_{xx}$, $S(\rho) = -\operatorname{Tr}(\rho \log_2 \rho)$ for the von Neumann entropy, and $\mathcal D_p$ for independent single-qubit phase-flip dephasing in the computational basis,

$$
(\mathcal D_p R)_{xy} = (1 - 2p)^{d_H(x,y)} R_{xy} .
$$

The quantity $S(D(R)) - S(\mathcal D_p R) = D_{\mathrm{rel}}(\mathcal D_p R \,\Vert\, D(R))$ is the relative entropy of coherence of $\mathcal D_p R$ in the computational basis. Define

$$
F_n(\delta,p) := \frac{1}{n} \max_{R \in \mathscr R_{n,d}} \big\{ S(D(R)) - S(\mathcal D_p R) \big\} .
$$

> **Conjecture 09 (Distance and Decoherence).** For every fixed $\delta \in (0,1/2)$ and $p \in [0,1/2]$,
> $$
> \boxed{\quad \lim_{n \to \infty} F_n(\delta,p) = \big[1 - h(\delta) - h(p)\big]_+ . \quad} \tag{C}
> $$

The problem is specific to the binary cube $\{0,1\}^n$. Over sufficiently large alphabets $q \ge 49$, algebraic-geometry codes exceed the corresponding $q$-ary Gilbert–Varshamov exponent, so the naive $q$-ary analogue fails even at $p = 0$.

**Gram-matrix readout view.** Any $R \in \mathscr R_{n,d}$ is the Gram matrix of weighted pure states $\sqrt{P_x}\,|v_x\rangle$ with prior $P_x = R_{xx}$ and pairwise orthogonality $\langle v_x | v_y \rangle = 0$ for $0 < d_H(x,y) < d$. Appending the product pure-state readout

$$
|\psi_x(p)\rangle = \bigotimes_{i=1}^n \big(\sqrt{1-p}\,|0\rangle + (-1)^{x_i}\sqrt{p}\,|1\rangle\big)
$$

produces the Gram matrix $\mathcal D_p R$, whose nonzero spectrum coincides with that of the classical-quantum ensemble $\{(P_x, |v_x\rangle \otimes |\psi_x(p)\rangle)\}$. Thus $S(D(R)) - S(\mathcal D_p R) = H(X \mid V \psi(p))$ is the conditional von Neumann entropy of the string $X \sim P$ given its short-range-orthogonal quantum record $V$ and the local pure-state readout $\psi(p)$.

## Two exact finite-length channel equivalences

Let $\mathscr G_{n,d}$ be the set of positive semidefinite correlation matrices $G \succeq 0$ on $\Omega_n$ with $G_{xx} = 1$ for all $x$ and $G_{xy} = 0$ for $0 < d_H(x,y) < d$. Each $G \in \mathscr G_{n,d}$ defines a generalized dephasing (Schur multiplier / Hadamard) quantum channel on $n$ qubits,

$$
\Phi_{G,p}(X) = G \circ \mathcal D_p(X) ,
$$

where $\circ$ is the entrywise product. Two identities hold unconditionally at **every finite block length $n$**:

1. **Maximum unassisted quantum capacity.**
   $$
   \boxed{\quad \max_{G \in \mathscr G_{n,d}} Q(\Phi_{G,p}) = n F_n(\delta,p) . \quad} \tag{A}
   $$
   *Proof sketch.* Choose unit vectors with $\langle v_y | v_x \rangle = G_{xy}$ and form the isometric dilation $|x\rangle \mapsto |x\rangle_B \otimes |v_x\rangle_{E_1} \otimes |\psi_x(p)\rangle_{E_2}$. Because the complementary channel $\Phi_{G,p}^c$ depends only on the output diagonal $D(X)$, $\Phi_{G,p}$ is degradable, so its regularized quantum capacity $Q(\Phi_{G,p})$ equals the single-letter maximum coherent information $S(B) - S(E)$ by Devetak–Shor. Pinching any input state $\sigma \mapsto D(\sigma)$ leaves the environment state unchanged while non-decreasing output entropy, reducing the maximization to diagonal inputs $P$ and yielding $R = \sqrt{P}\,G\sqrt{P} \in \mathscr R_{n,d}$. Conversely, every $R \in \mathscr R_{n,d}$ factors as $\sqrt{P}\,G\sqrt{P}$ with $P = D(R)$ and $G \in \mathscr G_{n,d}$ (completing zero-weight indices by mutually orthogonal unit vectors).

2. **Ancilla-assisted diamond-norm distinguishability from complete dephasing.**
   $$
   \boxed{\quad \max_{G \in \mathscr G_{n,d}} \|\Phi_{G,p} - D\|_\diamond = \max_{R \in \mathscr R_{n,d}} \|\mathcal D_p R - D(R)\|_1 . \quad} \tag{B}
   $$
   *Proof sketch.* By convexity, the diamond norm is achieved on a pure bipartite input $\sum_x \sqrt{P_x}\,|x\rangle_A |e_x\rangle_R$ with unit vectors $|e_x\rangle_R$. Because $\{|x\rangle_A |e_x\rangle_R\}_{x \in \Omega_n}$ is automatically orthonormal regardless of overlaps among $|e_x\rangle_R$, the output difference is the isometric image of $\mathcal D_p R - D(R)$ with $R = \sqrt{P}\,G\sqrt{P}$. No ancilla is required to achieve the supremum.

Write $p_*(\delta) \in (0,1/2)$ for the unique root of $h(p_*) + h(\delta) = 1$. By the unconditional single-bit increment bound $0 \le S(\mathcal D_q R) - S(\mathcal D_p R) \le n[h(q) - h(p)]$ and the [whole-string recovery lemma](entropy-to-error.md), the following three statements are equivalent:

* Conjecture `(C)` holds for every fixed $p \in [0,1/2]$;
* At $p = p_*(\delta)$, the maximum quantum capacity in `(A)` is $o(n)$;
* For every fixed $p > p_*(\delta)$, the maximum diamond-norm distance in `(B)` tends to $0$.

Below the threshold ($h(p) + h(\delta) < 1$), both sides of `(B)` converge **unconditionally** to $2$ (via uniform pure superpositions over greedy distance-$d$ codes and typical phase-error subspace projectors). Above the Delsarte/Krawtchouk spectral threshold $p > p_{\mathrm{LP}}(\delta) := \frac12 - \sqrt{\delta(1-\delta)}$, both sides of `(B)` decay **unconditionally** exponentially fast in $n$; see [`spectral-smoothing.md`](spectral-smoothing.md). Closing the interval $(p_*(\delta),\, p_{\mathrm{LP}}(\delta)]$ is the open mathematical core.

## Four consequences across distinct areas

1. **Binary error-correcting codes (Gilbert–Varshamov exponent, 1952).** Taking $p = 0$ and $R = \frac{1}{|C|} \mathbf 1_C \mathbf 1_C^*$ for any binary code $C \subseteq \{0,1\}^n$ of minimum distance at least $\lceil \delta n \rceil$ yields $\frac{1}{n}\log_2 |C| \le F_n(\delta,0)$. Together with greedy ball-covering, `(C)` implies $\lim_{n\to\infty} \frac{1}{n}\log_2 A_2(n,\lceil \delta n\rceil) = 1 - h(\delta)$ for all (not necessarily linear) binary codes.
2. **Minimum entropy and noisy smoothing of $k$-wise independent distributions.** For any probability law $\mu$ on $\{0,1\}^n$ whose marginals on fewer than $d = \lceil \delta n \rceil$ coordinates are uniform, normalized Hadamard conjugation $R = H^{\otimes n}\operatorname{diag}(\mu) H^{\otimes n}$ satisfies $R_{xy} = 2^{-n}\mathbb E_{Z\sim\mu}[(-1)^{(x\oplus y)\cdot Z}]$, placing $R \in \mathscr R_{n,d}$ with $D(R) = 2^{-n} I_n$ and mapping $\mathcal D_p$ to independent $\operatorname{Ber}(p)$ bit flips $E_p$. Thus `(C)` implies
   $$
   H(Z \oplus E_p) \ge n\min\{1,\, h(\delta) + h(p)\} - o(n), \qquad
   h(p) + h(\delta) > 1 \implies d_{\mathrm{TV}}(Z \oplus E_p,\, U_n) \to 0 ,
   $$
   uniformly over all weighted $(d-1)$-wise independent laws $Z$. At $p = 0$ this gives the sharp minimum Shannon entropy $n h(\delta) - o(n)$ (matched up to $o(n)$ by Carathéodory mixtures of at most $\sum_{j=0}^{d-1}\binom{n}{j} + 1$ atoms, which also force $d_{\mathrm{TV}}(Z \oplus E_p, U_n) \to 1$ unconditionally whenever $h(p) + h(\delta) < 1$).
3. **Orthogonal rank of Hamming graphs and zero-error quantum communication.** Let $G_{n,d}$ connect $x \ne y \in \{0,1\}^n$ whenever $d_H(x,y) < d$, and let $\xi(G_{n,d})$ be the minimum dimension of a complex vector assignment with orthogonal adjacent vectors. Assigning normalized vectors with uniform prior gives $n - \log_2 \xi(G_{n,d}) \le n F_n(\delta,0)$, while Fourier characters over the sparse $(d-1)$-wise independent law above match the upper bound. Hence `(C)` implies
   $$
   \lim_{n\to\infty} \frac{1}{n}\log_2 \xi(G_{n,d}) = h(\delta) ,
   $$
   determining the exact asymptotic qubit cost $\lceil \log_2 \xi(G_{n,d}) \rceil$ of one-way zero-error quantum disambiguation without shared entanglement.
4. **Whole-string quantum readout under arbitrary priors.** Combining $F_n(\delta,p_*) \to 0$ with the [local ball compression lemma](entropy-to-error.md) ($P_e^*(X \mid V') \le \frac{4\ln 2}{sd} H(X \mid V)$, extended also to mixed-state records $\omega_x$ with pairwise orthogonal supports at $0 < d_H(x,y) < d$) implies that for every fixed $p > p_*(\delta)$, the pretty-good measurement (PGM) recovers the entire string $X$ with vanishing error probability uniformly across all priors and short-range-orthogonal quantum side records.

*Boundary with general quantum error-correcting codes, and the pure-code / quantum-memory extension `(M)`.* The computational-basis zero-band condition in `(C)` **cannot** be replaced by arbitrary degenerate quantum code distance: appending $n$ fixed $|+\rangle$ qubits to a linear-distance stabilizer code preserves relative quantum distance up to constant scaling, yet single-qubit $X$ measurements distinguish $\mathcal D_p$ from $D$ with trace-norm distance tending to $2$ for every fixed $p < 1/2$; see [`DELIV-04.md` §4](../s-tier-arena/deliverables/DELIV-04.md). By contrast, requiring $(d-1)$-local marginals to be maximally mixed and decoupled from an arbitrary quantum memory $E$ ($\rho_{A_S E} = (I_2/2)^{\otimes |S|}\otimes \rho_E$ for $|S| < d$) yields an [isotropic extension `(M)`](local-entropy-duality.md) for classical bits ($q=2$) and qubits under depolarizing noise ($q=4$), predicting $[\log_2 q - H_q(\delta) - H_q(p)]_+$ (which would additionally bound pure QECC rates by $1 - H_4(\delta)$ and fix the maximal $k$-uniformity fraction of $n$-qubit pure states at the hashing root $\delta_0 \approx 0.18928962491523$), accompanied by [sandwiched Rényi-2 Delsarte LP bounds improving on first MRRW near $p=0$ and a 192-bit Arb counterexample refuting anisotropic Pauli weights](local-entropy-bounds.md).

## What is proved unconditionally and what would refute 09

| Component | Unconditional status | Reference |
|---|---|---|
| Lower bound $\liminf_n F_n(\delta,p) \ge [1 - h(\delta) - h(p)]_+$ and diamond-norm limit $2$ for $h(p)+h(\delta)<1$ | Proved | [`DELIV-03.md` §3](../s-tier-arena/deliverables/DELIV-03.md), [`DELIV-04.md` §1.2](../s-tier-arena/deliverables/DELIV-04.md) |
| Finite-length channel identities `(A)` and `(B)` | Proved | [`DELIV-04.md` §1](../s-tier-arena/deliverables/DELIV-04.md) |
| Non-uniform whole-string recovery $P_e^*(X \mid V') \le \frac{4\ln 2}{sd} H(X \mid V)$ via Löwner–Heinz ball compression | Proved (241 matrix checks, residual $\le 6.33 \times 10^{-13}$) | [`entropy-to-error.md`](entropy-to-error.md), [`verify_04.py`](verify_04.py) |
| Exponential trace-norm decay for $p > \frac12 - \sqrt{\delta(1-\delta)}$ and tight barrier for entrywise adjacency bounds | Proved | [`spectral-smoothing.md`](spectral-smoothing.md) |
| Obstruction theorem `(T)`: single-type greedy block amplification `(5)` can **never** violate `(C)` at any block size $b$ | Proved + 24 180-bit Arb witness certificates & 150 matrix regressions | [`finite-obstruction.md`](finite-obstruction.md), [`check_obstruction.py`](check_obstruction.py), [`verify_04.txt`](verify_04.txt) |

**How to refute 09.** A single binary code family exceeding $1 - h(\delta)$, a sequence of $(d-1)$-wise uniform distributions with Shannon entropy strictly below $n h(\delta) - \Omega(n)$, or a family of band-gapped states $R_n \in \mathscr R_{n,\lceil \delta n\rceil}$ retaining $\Omega(n)$ coherent information at $p_*(\delta)$ would overturn the conjecture immediately. Because [Theorem `(T)`](finite-obstruction.md) proves that single-block type-class greedy amplification cannot produce such a counterexample—its objective controls minimal coupling cost $L(\delta)$ rather than prior entropy $H(P)$—any valid attack must exploit multi-block non-product correlations or non-commutative phase cancellation across the distance-$d$ boundary directly at growing $n$.
