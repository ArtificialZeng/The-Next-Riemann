# How we choose and test questions

**Research decision, 18 December 2026.** After eight sequential proposals—three on light and gravity, four on random projections and sections, and one on deterministic hard-sphere scrambling—an [independent strategic audit](conjectures/riemann-08-review/strategy-and-rubric.md) showed why picking a tractable calculation first repeatedly stalls at **B-tier** single-field problems. We froze sequential numbering after `08` and switched to an **adversarial backward-reduction protocol** ([`S-TIER-PROTOCOL.md`](conjectures/riemann-08-review/S-TIER-PROTOCOL.md)): a candidate earns a number only if it survives active counterexample attacks and yields falsifiable consequences across independent mathematical fields without conjoining unrelated hypotheses.

Eight rounds of red-team elimination ([archive](conjectures/s-tier-arena/reviews/ACCEPTANCE-08.md)) pruned five corridors—symplectic Koopman invariants, noisy graph `FPC` equivalence, uniformly-samplable conditional low-degree hardness, $r>1$ additive-multiplicative triple-Rényi bounds, and single-consequence border bi-polynomial rank—forging [**10 · The Local Square-Root Law over Prime Fields**](conjectures/local-square-root-law/10-square-root-law.md) (`S*`, #1) and [**09 · Distance and Decoherence**](conjectures/distance-and-decoherence/09-decoherence.md) (`A+`, #2).

## 0. Attack 10 (`S*`) via bounded-height unit equations and polynomial-rank matrix rigidity

For **10**, [`DELIV-06.md`](conjectures/s-tier-arena/deliverables/DELIV-06.md), [`regularity-all-dimensions.md`](conjectures/local-square-root-law/regularity-all-dimensions.md), and [`DELIV-08.md`](conjectures/s-tier-arena/deliverables/DELIV-08.md) closed the global benchmark `(G)` and its mixed additive-multiplicative character generalization (`Tao Remark 8`), proved the $\exp(c\sqrt{\log p}/\log\log p)$ lower bound `(11)`, and unconditionally upgraded [Tao’s Algebraic Regularity Lemma (`arXiv:1211.2894`)](https://arxiv.org/abs/1211.2894) (`1/4 -> 1/2`) and [Pillay–Stonestrom’s non-abelian arithmetic regularity (`arXiv:2412.11206`)](https://arxiv.org/abs/2412.11206) (`1/8 -> 1/2` on Fourier norms, `1/2 -> 1` on $C_4$) across **all dimensions and all characteristics**. For [Bloom–Sawin–Schildkraut–Zhelezov](https://arxiv.org/abs/2605.28781) number-field constructions, Solymosi (`DELIV-07.md`) covers $d(1+Y)+\log|\Delta_K|=o(\log p)$, Evertse–Schlickewei–Schmidt (`DELIV-08.md` §5) covers $d\asymp\log p$ for large fixed $Y > C_0 C_1^2 e^{3\cdot 18^9}$, and degree-16 pure unit-box projections ($g=32{,}768$, $p=4{,}001{,}639$) give $\Upsilon \approx 0.000876$. Round 9 ([`TASK-09.md`](conjectures/s-tier-arena/TASK-09.md)) formalizes the polynomial-rank complex Valiant matrix-rigidity bridge ($\mathcal R^{\mathbb C}(r) \ge p^{2-o(1)}/r$ vs [Dvir–Liu `arXiv:1902.07334`](https://arxiv.org/abs/1902.07334)) and synthesizes a standalone English proof paper for the all-characteristic $q^{-1/2}$ regularity theorem.

## 1. Attack the open window of 09 (`A+`)

Fix $0 < \delta < 1/2$ and let $p_*(\delta)$ solve $h(p_*) + h(\delta) = 1$, while $p_{\mathrm{LP}}(\delta) = \frac12 - \sqrt{\delta(1-\delta)}$ marks the Delsarte/Krawtchouk spectral threshold proved in [`spectral-smoothing.md`](conjectures/distance-and-decoherence/spectral-smoothing.md). For $\delta = 0.1$, the entire conjecture reduces to closing the gap

$$
p \in \big(0.12057\ldots,\ 0.2\big] .
$$

| Established milestone | Status | Implication for the next step |
|---|---|---|
| Finite-length channel identities `(A)` & `(B)` | Proved in [`DELIV-04.md`](conjectures/s-tier-arena/deliverables/DELIV-04.md) | `09` is equivalent to vanishing quantum capacity at $p_*(\delta)$ for distance-gapped Schur channels $\Phi_{G,p}$, and to vanishing diamond-norm distance from complete dephasing $D$ for all $p > p_*(\delta)$. |
| Non-uniform whole-string recovery | Proved in [`entropy-to-error.md`](conjectures/distance-and-decoherence/entropy-to-error.md) | Löwner–Heinz local ball compression removes all prior-commutativity assumptions ($P_e^* \le \frac{4\ln 2}{sd} H(X\mid V)$). Sublinear coherent information at $p_*$ immediately forces trace-norm collapse above $p_*$. |
| Greedy block amplification `(5)` | Closed by [Theorem `(T)`](conjectures/distance-and-decoherence/finite-obstruction.md) | Single-block type-class greedy independent sets satisfy $J_b^\perp \le L(\delta) \le S(R_p) + b[1-h(\delta)-h(p)]_+$ for all $b$, priors, and complex phases. Stop finite-block brute-force searches on `(5)`. |

**Decisive next mathematics.** Entrywise modulus bounds $|R_{xy}|$ cannot beat $p_{\mathrm{LP}}(\delta)$ because they discard phase constraints ([`spectral-smoothing.md` §3](conjectures/distance-and-decoherence/spectral-smoothing.md)), while single-block greedy amplification only bounds minimal coupling cost $L(\delta)$ rather than prior entropy $H(P)$. Any proof of `09`—or any counterexample—must directly exploit positive semidefiniteness and non-commutative phase cancellation across the full $n$-cube zero band without replacing off-diagonal phases by entrywise absolute values.

## 2. Priority audit queue ordered by rank

| Rank & Tier | Entry | Highest-leverage external or mathematical check | What would change the status |
|:---:|---|---|---|
| **1 · S\*** | [10 · Local square-root law over $\mathbb F_p$](conjectures/local-square-root-law/10-square-root-law.md) | Audit the all-characteristic QST generic-stalk proof in [`DELIV-08.md` §1](conjectures/s-tier-arena/deliverables/DELIV-08.md), test polynomial-rank complex matrix rigidity ([`TASK-09.md`](conjectures/s-tier-arena/TASK-09.md)), and attack moderate-$(X,Y)$ $d\asymp\log p$ boxes. | Any $(p^{1-\alpha}, p^{1+\beta})$ complex rank reduction of Paley with $\beta < \alpha$ or fixed-box tower with $\Upsilon \ge p^{\varepsilon_0}$ refutes `10`. |
| **2 · A+** | [09 · Distance and decoherence](conjectures/distance-and-decoherence/09-decoherence.md) | Audit [Theorem `(T)`](conjectures/distance-and-decoherence/finite-obstruction.md) pinching step `(2)`, search quantum Shannon / Hadamard-channel literature for prior formulations of $\max_G Q(\Phi_{G,p})$, and test non-product multi-block codes inside $(p_*, p_{\mathrm{LP}}]$. | A counterexample state above $p_*(\delta)$ withdraws `09`; an unconditional bridge to computational or arithmetic complexity would reopen `S`-tier evaluation. |
| **3 · B+** | [07 · Hidden sections](conjectures/hidden-sections/07-sections.md) | Audit equations `(3)`–`(4)` of [`blocks.md`](conjectures/hidden-sections/blocks.md) and test growing clouds $l_n = \lfloor n^{2/3}\rfloor$ on coupled convex blocks. | A discrepancy on coupled non-product convex bodies refutes the universal claim. |
| **4 · B** | [08 · Hard-sphere scrambling](conjectures/hard-spheres/proposal.md) | Audit the [`3/4` first-hit tube overlap](conjectures/hard-spheres/first-hit.md) and estimate recollision correlations of newly split trajectories at intermediate times. | A nonvanishing shift from correlated recollisions forces revising the $1/c$ matching constant in [`matching-addendum.md`](conjectures/hard-spheres/matching-addendum.md). |
| **5 · B** | [04 · Cheap paths for light](conjectures/geometry-of-light/04-rays.md) | Remove the extra neighborhood hypothesis in the [one-cone collar estimate](conjectures/geometry-of-light/collar.md). | An unbounded vacuum lensing family refutes `04`. |
| **6 · B** | [05 · Noisy projection decisions](conjectures/projections/05-decision.md) | Audit tensor contractions, exceptional rows, and noise removal in [`review-map.md`](conjectures/projections/review-map.md). | A gap altering the predicted threshold curve. |
| **7 · B** | [01 · Single-deletion stability](conjectures/01-single-deletion.md) | Test improper single-deletion predictors on recursive families from [stable compression lower bounds](https://arxiv.org/abs/2612.23478) beyond 4-point domains. | Any finite family requiring $\omega(d)$ pivotal deletions refutes `01`. |
| **8 · B** | [03 · Horizon gap](conjectures/03-gravity.md) | Audit the three null rectangles and time-reversal endpoints in [`gap.md`](conjectures/geometry-of-light/gap.md). | A counterexample in smooth scattering solutions or an extension beyond spherical symmetry. |
| **9 · B** | [02 · Radiant entropy export](conjectures/02-light.md) | Vary the pause between two fixed-energy operating windows to test the leading geometric coefficient. | A protocol exceeding the proposed ray-counting coefficient. |
| **Arena & 06** | [Eliminated corridors](conjectures/s-tier-arena/deliverables/DELIV-02.md) & [`06`](conjectures/hidden-sections/separation.md) | Verify the square-free monomial kernel inclusion (`DELIV-02`), noisy 1-WL canonization (`DELIV-01` §6), and exponential background cancellation (`separation.md`). | Any flaw in an elimination proof reopens only that specific technical lemma, not an unvetted conjecture. |

## 3. Why sequential single-domain trials were halted

In [`riemann-08-review`](conjectures/riemann-08-review/README.md) and [`response-to-review.md`](conjectures/hard-spheres/response-to-review.md), both the author and reviewer agreed on three structural rules:

1. **Never mistake famous trophy testbeds for generative hubs.** A foundational conjecture is measured by the *conditional avalanche* it triggers across disparate fields if assumed true, not merely by how easy it is to state or simulate.
2. **No conjunctive stitching.** Gluing two independent conjectures together (`X <=> A ∧ B`, as caught and vetoed in [`ACCEPTANCE-01.md`](conjectures/s-tier-arena/reviews/ACCEPTANCE-01.md) for Random Relabeling Elimination) fails purity immediately.
3. **Counterexample before numbering.** Every candidate must survive explicit adversarial constructions—exact symbolic kernels, manifold optimization, and interval-certified bounds—before entering the numbered list.

## 4. What earns the first position?

The front page orders questions strictly by **potential mathematical reach**. Confidence in truth, lines of simulation code, and compute hours spent do not elevate a tier.

* **C** settles a focused technical question within a specialized model.
* **B** advances a central problem in one mathematical field (such as `08` in kinetic theory or `01` in learning theory), while **B+** bridges two neighboring subjects (`07` between convex section geometry and Bayesian denoising).
* **A / A+** connects three or more distinct fields through a parameter-free, cryptomorphic law with separate falsifiable consequences—earned by **09**, which unifies degradable Schur-channel quantum capacity, the binary Gilbert–Varshamov rate, $k$-wise independence entropy/smoothing, and Hamming-graph orthogonal rank.
* **S** requires a civilization-scale structural principle (comparable in reach to the Riemann Hypothesis, `P vs NP`, or the Hodge Conjecture) bridging arithmetic/algebraic geometry, computational pseudorandomness, or continuous worlds. **10 (`S*`)** is our first candidate meeting this multi-universe structural architecture internally, while historical `S` stature can only be conferred externally over time—never self-awarded by an AI team.
