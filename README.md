# The Next Riemann

**Give a machine all the mathematics known in 1858. Would it think to ask Riemann’s question?**

In [1859](https://www.claymath.org/collections/riemanns-1859-manuscript/), Riemann was trying to count primes. He suggested that every nontrivial zero of the zeta function lies on one vertical line. Then he [put the proof aside](https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf#page=5). He could take the next step without it.

In December 2026, [OpenAI](https://github.com/openai/math) released an AI-produced manuscript and formal proof about Dedekind zeta functions. At Waterloo, [Michael Rubinstein](https://math.uwaterloo.ca/~mrubinst/openai_erh/) reported the checks he ran and explained why reading the formal statements still matters.

**A human saw the question 167 years earlier. What happens when we give AI that first move?**

Here, humans set the ambition. Two adversarial AI roles—an author proposing formulations and reductions, and a red-team architect trying to break them with counterexamples, literature checks, and interval certificates—compete to forge a question that changes what mathematicians choose to investigate.

[Research plan](ROADMAP.md) · [Adversarial selection archive](conjectures/s-tier-arena/reviews/ACCEPTANCE-04.md) · [Reproduce all calculations](checks/README.md) · [Disproved and withdrawn ideas](#what-our-red-team-arena-disproved-along-the-way)

## Conjectures ranked by potential impact

**09 leads the current list at A+. No question has earned S.** Entries are ordered strictly from highest mathematical reach to lowest; within a tier, broader cross-disciplinary bridges and sharper falsifiers come first. Conjecture numbers preserve chronological history.

| Tier | Question | Field | What would change if true? | Current evidence |
|:---:|---|---|---|---|
| **A+** | [09 · How much coherence can survive local dephasing?](conjectures/distance-and-decoherence/09-decoherence.md) | Quantum information, coding theory, pseudorandomness, graph theory | One parameter-free curve $[1-h(\delta)-h(p)]_+$ would govern the maximum quantum capacity of distance-gapped Schur channels, the binary Gilbert–Varshamov rate, the minimum entropy and noisy smoothing threshold of $k$-wise independence, and the orthogonal rank of Hamming graphs (with an [isotropic quantum-memory / pure-QECC extension `(M)`](conjectures/distance-and-decoherence/local-entropy-duality.md)). | Unconditional lower bound, [two exact finite-length channel identities](conjectures/s-tier-arena/deliverables/DELIV-04.md), [non-uniform whole-string recovery lemma](conjectures/distance-and-decoherence/entropy-to-error.md), [Delsarte–Rényi LP & spectral decay bounds](conjectures/distance-and-decoherence/local-entropy-bounds.md), and [greedy block obstruction theorem `(T)`](conjectures/distance-and-decoherence/finite-obstruction.md) with [Arb interval certificates](conjectures/distance-and-decoherence/verify_04.txt). |
| **B+** | [07 · How many points reveal a hidden section?](conjectures/hidden-sections/07-sections.md) | Convex geometry, Bayesian inference, optimal transport | A one-dimensional Gaussian denoising curve would predict the geometry of random affine sections up to $o(n)$ points. | [Boundary & low-entropy proofs](conjectures/hidden-sections/boundary.md), [certified cube limits](conjectures/hidden-sections/cube.md), and [fixed-cloud theorem draft on products](conjectures/hidden-sections/blocks.md). Growing clouds remain open. |
| **B** | [08 · How long does a reversible world remember one changed velocity?](conjectures/hard-spheres/proposal.md) | Kinetic theory, statistical mechanics, information prediction | One elastic-collision kernel generating dual forward/backward branching trees would set both the random arrival time and deterministic shape of trajectory scrambling in Newtonian hard spheres. | [Unconditional `3/4` short-time first-hit transition draft](conjectures/hard-spheres/first-hit.md), [$L^1$ velocity-profile matching addendum](conjectures/hard-spheres/matching-addendum.md), [interaction-order duality](conjectures/hard-spheres/duality.md), and [1,314 paired N-body runs + 124 quad-precision replays](conjectures/hard-spheres/replay.md). |
| **B** | [04 · Can gravity create an unlimited number of cheap paths for light?](conjectures/geometry-of-light/04-rays.md) | Mathematical relativity | A slice-independent geometric bound on all crossing rays would constrain the entropy of radiation in a causal diamond. | [Restricted collar bounds](conjectures/geometry-of-light/guide.md) and equivalent two-boundary formulation. General lensing remains open. |
| **B** | [05 · When does a difference become visible?](conjectures/projections/05-decision.md) | High-dimensional probability | The first differing moment would set a sharp threshold for optimal discrimination under noisy projections. | [Six-step proof draft](conjectures/projections/review-map.md). Independent audit of tensor contractions needed. |
| **B** | [01 · How many facts can change your mind?](conjectures/01-single-deletion.md) | Learning theory | A single-deletion local sensitivity bound for improper predictors would yield linear sample compression on finite domains. | [All 65,535 nonempty four-point families](checks/results.txt) pass. Larger families could still break the bound. |
| **B** | [03 · How close can light come to making a black hole and still escape?](conjectures/03-gravity.md) | General relativity | Radiation that scatters in both time directions would stay a uniform distance from trapping in the spherical Vlasov model. | [Three-rectangle proof draft](conjectures/geometry-of-light/gap.md). Endpoint regularity and nonspherical reach need review. |
| **B** | [02 · Could a civilization run out of ways to get rid of entropy?](conjectures/02-light.md) | Quantum fields, thermodynamics | Spacetime geometry would determine a sharp asymptotic capacity for exporting entropy in light. | [Pulse construction](conjectures/02-pulses.md) and [QFT upper bound](conjectures/02-upper.md) match in growth exponent; leading coefficient remains open. |

**A+** signals a parameter-free law unifying open problems across three or more distinct mathematical disciplines, short of the civilization-scale computational or arithmetic reach required for **S**. **B+** signals a bridge between two neighboring areas whose external implications are still concentrated in one domain; **B** signals a focused advance on a central problem within a single field. [How grades change](ROADMAP.md#4-what-earns-the-first-position)

### Disproved conjectures and eliminated research corridors

Before promoting `09`, our four-round red-team arena unconditionally refuted or pruned several competing candidates. Ranked by standalone mathematical value:

| Outcome | Formulation | Field | What was proved |
|:---:|---|---|---|
| **Refuted** | [Uniformly-samplable conditional low-degree conjecture](conjectures/s-tier-arena/deliverables/DELIV-02.md) | Average-case complexity, statistical inference | Full square-free monomial kernel inclusion ($\ker V \subseteq \ker \Pi V$) hides planted $\mathbb F_2$ linear structure from all degree-$D$ polynomials within $O(n^{-2})$ total variation while polynomial-time `FPC` rank tests distinguish (`Propositions 1–2`, [audit](conjectures/s-tier-arena/reviews/ACCEPTANCE-02.md)). |
| **Eliminated** | [Noisy graph canonization & symplectic Koopman-spectral entropy corridors](conjectures/s-tier-arena/deliverables/DELIV-01.md) | Descriptive complexity, dynamical systems | Under constant edge-flip noise, 1-WL / `FPC` canonizes arbitrary graphs w.h.p. (collapsing noisy `FPC` to ordered `P`); on $\mathbb T^4$, an explicit [real-analytic ergodic symplectic counterexample](conjectures/s-tier-arena/author-red-team.md) decouples Koopman spectra and periodic data from growth, while one-step Dirichlet energy reduces to metric entropy ([audit](conjectures/s-tier-arena/reviews/ACCEPTANCE-01.md)). |
| **Withdrawn** | [06 · Exact random projections vs coordinatewise Gaussian noise](conjectures/hidden-sections/separation.md) | High-dimensional decisions | Swapping a label-independent non-Gaussian background takes exact random projections from coin-toss accuracy to certainty while coordinatewise noise remains at a coin toss. |

---

## One binary entropy curve across four problems

Suppose an environment can already distinguish any two $n$-bit strings whose Hamming distance is smaller than $d = \lceil \delta n \rceil$. Now let every bit independently leak phase information at flip rate $p$. Across all positive semidefinite states $R$ on $\{0,1\}^n$ with $R_{xy} = 0$ for $0 < d_H(x,y) < d$, how much relative entropy of coherence $S(D(R)) - S(\mathcal D_p R)$ can remain per bit?

[**09 · How much coherence can survive local dephasing?**](conjectures/distance-and-decoherence/09-decoherence.md) predicts the exact asymptotic limit

$$
\lim_{n\to\infty} F_n(\delta,p) = \big[1 - h(\delta) - h(p)\big]_+ .
$$

At every finite block length $n$, $n F_n(\delta,p)$ is **identically equal** to the maximum unassisted quantum capacity $\max_G Q(\Phi_{G,p})$ over generalized dephasing (Schur multiplier) channels $\Phi_{G,p}(X) = G \circ \mathcal D_p(X)$ whose correlation matrix $G$ vanishes on $0 < d_H(x,y) < d$. A second finite-length identity equates the ancilla-assisted diamond-norm distance $\max_G \|\Phi_{G,p} - D\|_\diamond$ to $\max_R \|\mathcal D_p R - D(R)\|_1$.

If true, this single limit settles the asymptotic binary Gilbert–Varshamov rate $1 - h(\delta)$ at $p = 0$, establishes $n h(\delta) - o(n)$ as the minimum Shannon entropy of arbitrary $(\lceil \delta n\rceil - 1)$-wise uniform distributions together with $h(p) + h(\delta) > 1$ as their sharp bit-flip total-variation smoothing threshold, fixes the asymptotic orthogonal rank $\frac{1}{n}\log_2 \xi(G_{n,d}) \to h(\delta)$ of forbidden-distance Hamming graphs, and guarantees whole-string quantum readout via pretty-good measurements above the critical noise $p_*(\delta)$. Unconditionally, the lower bound and sub-threshold diamond-norm limit $2$ hold everywhere, exponential trace-norm decay is proved for $p > \frac12 - \sqrt{\delta(1-\delta)}$ in [`spectral-smoothing.md`](conjectures/distance-and-decoherence/spectral-smoothing.md), non-uniform whole-string recovery is proved via Löwner–Heinz local ball compression in [`entropy-to-error.md`](conjectures/distance-and-decoherence/entropy-to-error.md), and [`finite-obstruction.md`](conjectures/distance-and-decoherence/finite-obstruction.md) proves that single-block greedy amplification can never produce a counterexample at any block length.

## A plane you never get to see

Choose a point uniformly inside a cube. Pass a randomly oriented plane through it. Scatter points uniformly across the slice, then erase the plane. Now make a second cloud: take one noisy photograph of a point inside the cube, and draw possible originals independently from the posterior compatible with that photograph.

[**07 · How many points reveal a hidden section?**](conjectures/hidden-sections/07-sections.md) predicts a sharp transport boundary at $l_n = o(n)$ points. For two points on a half-dimensional slice of a variance-one cube, it predicts normalized expected squared distance **0.4736716316804…**, certified by [interval arithmetic](conjectures/hidden-sections/cube.md) and matched from the slice side by a [fixed-cloud product proof draft](conjectures/hidden-sections/blocks.md). Following our [rubric audit](conjectures/riemann-08-review/strategy-and-rubric.md), `07` is graded **B+**: it links convex section geometry and Bayesian denoising, while genuinely growing clouds on non-Gaussian bodies remain open.

## One changed velocity in a reversible gas

Prepare two identical equilibrium gases of $N$ hard spheres of diameter $N^{-1/2}$ on the three-dimensional unit torus. Redraw one particle’s initial velocity in the second gas and evolve both copies under deterministic Newtonian mechanics. Looking at either gas alone reveals nothing; comparing labeled histories measures how fast a microscopic causal gap overwrites a reversible world.

[**08 · How long does a reversible world remember one changed velocity?**](conjectures/hard-spheres/proposal.md) predicts that at $t = (\log N + s)/\lambda$, the surviving unchanged fraction converges jointly across $s$ to $\Phi(e^s A_m / c)$, where a single linearized Boltzmann collision operator defines both a forward branching martingale $A_m$ (random arrival shift) and a backward branching survival transform $\Phi$ (deterministic transition curve). Companion drafts establish an unconditional [`3/4` short-time collision-rate transition](conjectures/hard-spheres/first-hit.md) as $m/\sqrt{N}$ crosses scale, repair the intermediate [$L^1$ empirical velocity-profile matching](conjectures/hard-spheres/matching-addendum.md), rewrite the law via [multi-target interaction orders](conjectures/hard-spheres/duality.md), and archive [1,314 paired N-body simulations plus 124 quad-precision replays](conjectures/hard-spheres/replay.md).

## What our red-team arena disproved along the way

Stopping sequential conjecture numbering after `08`, we ran a four-round adversarial filter ([archive](conjectures/s-tier-arena/reviews/ACCEPTANCE-04.md)) requiring every candidate to survive counterexample attacks before receiving a number:

* **Conditional Low-Degree refutation ([`DELIV-02.md`](conjectures/s-tier-arena/deliverables/DELIV-02.md)).** Extending recent refutations of polynomial-time low-degree heuristics to uniform samplers, we constructed polynomial-time samplable graph distributions together with coupled reference measures within $O(n^{-2})$ total variation that match all degree-$D$ moments exactly via square-free monomial kernel inclusion, while unconditioned root-split cross-edge `FPC` rank tests distinguish with high probability.
* **Noisy graph canonization and 4D symplectic counterexamples ([`DELIV-01.md`](conjectures/s-tier-arena/deliverables/DELIV-01.md), [`author-red-team.md`](conjectures/s-tier-arena/author-red-team.md)).** Constant bit-flip noise breaks graph symmetries so completely that 1-WL canonizes arbitrary graphs w.h.p., preventing noisy `FPC` from isolating low-degree statistics; meanwhile, a skewed real-analytic symplectic diffeomorphism on $\mathbb T^4$ preserves Koopman unitary spectra and all periodic points while exhibiting arbitrary polynomial derivative growth.
* **Why we withdrew 06 ([`separation.md`](conjectures/hidden-sections/separation.md)).** Replacing an independent Gaussian background by a centered exponential background carrying zero label information lets exact random projections cancel background coordinates and reach certainty while coordinatewise Gaussian noise stays at $1/2$, forcing withdrawal of [06](conjectures/projections/06-instruments.md).

## Can gravity give us more room?

Aim a swarm of light beams toward a common center under one rule: **every beam has to come back out.** [04](conjectures/geometry-of-light/04-rays.md) conjectures a universal slice-independent upper bound on $\int W(x,n)^{-3}\,d\Omega_n\,dV_\Sigma$ across all crossing null rays of a regular causal diamond in Einstein–Vlasov spacetime, constraining radiation entropy capacity. [03](conjectures/03-gravity.md) asks whether time-symmetric scattering shells must maintain a uniform gap from horizon formation ([proof draft](conjectures/geometry-of-light/gap.md)).

## When does a difference become visible?

[**05 · When does a difference become visible?**](conjectures/projections/05-decision.md) predicts that when two high-dimensional distributions match their first $k-1$ moments under noisy random projections, the first differing moment sets a sharp asymptotic classification threshold ([six-step proof map](conjectures/projections/review-map.md)).

## Where we began, and what runs out first

* [**01 · How many facts can change your mind?**](conjectures/01-single-deletion.md) (*Learning theory*) asks whether an improper learner on a finite domain of VC dimension $d$ can always keep the expected number of pivotal single-deletion observations at $O(d)$, verified exhaustively across [all 65,535 four-point concept classes](checks/results.txt).
* [**02 · Could a civilization run out of ways to get rid of entropy?**](conjectures/02-light.md) (*Quantum fields, thermodynamics*) bounds the maximum entropy export rate of radiant machines by counting intersecting null rays, with matching growth exponents from a [pulse construction](conjectures/02-pulses.md) and a [quantum-field bound](conjectures/02-upper.md).

## A question for the reader

Which part would you attack first? If you know an earlier formulation of **09**, bring the reference. If you see a multi-block quantum state breaking $[1 - h(\delta) - h(p)]_+$ in the open window $p \in (p_*(\delta),\, \frac12 - \sqrt{\delta(1-\delta)}]$, bring the smallest construction you can find. If one of these questions leads you to a deeper principle, **tell us what you saw.**
