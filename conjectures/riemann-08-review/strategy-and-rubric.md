# Evaluation of the Tier Rubric & Strategic Roadmap Toward S-Tier Questions

## 1. Critique of the Current S/A/B/C/D Rubric

The five-level structure (`D -> C -> B -> A -> S`) is directionally reasonable, **but three calibration errors in its anchor examples and operational criteria are steering problem selection into a B-tier local optimum:**

1. **Wrong A-tier anchors (confusing "famous & hard testbeds" with "generative structural hubs"):**
   * Placing **Goldbach's Conjecture** and the **Twin Prime Conjecture** as A-tier ("cross-disciplinary foundational problems") is historically inaccurate. Both are famously hard *trophy testbeds* inside analytic number theory, not cross-disciplinary foundations: assuming Goldbach is true unlocks almost **no** theorems in other branches of mathematics. By contrast, **ABC** (or **KLS**, **Kakeya**, **Unique Games**) is genuinely A/A+ because assuming it collapses dozens of major theorems as corollaries.
   * **Side effect on AI planning:** Treating "clean statement + hard-to-prove sharp limit/constant" as the hallmark of high tiers incentivizes inventing **terminal observable calculations** (`05`, `07`, `08`) — questions where an explicit curve or constant (`0.47367...`, `Phi(e^s A_m/c)`) is predicted, yet *no other theorem in mathematics waits on that prediction as a black-box hypothesis*.

2. **Confusing narrative cross-disciplinarity with structural duality:**
   * Wrapping an inequality in a civilization/physics story (`02`–`04`: planetary entropy export; `08`: reversible gas memory) creates *expository* appeal, not S-tier mathematical reach.
   * Every genuine S-tier problem (**Riemann Hypothesis, P vs NP, Hodge, BSD, Langlands, Geometrization**) equates **two pre-existing, alien mathematical categories** with zero arbitrary scaffolding:
     * *RH:* Discrete arithmetic (prime error $O(x^{1/2+\epsilon}){}$) $\Longleftrightarrow$ Complex-analytic/spectral geometry ($\mathrm{Re}(\rho)=1/2$).
     * *Hodge:* Soft topological/analytic cohomology $(p,p)\cap H^{2p}(X,\mathbb Q)$ $\Longleftrightarrow$ Rigid algebraic cycles cut out by polynomials.
     * *P vs NP / UGC:* Existential verification $\Longleftrightarrow$ Constructive polynomial time, bound together by **universal completeness (reductions)** so thousands of problems share one fate.

3. **The "Self-Proof Selection Bias" (fatal to S-tier generation):**
   * Across `01`–`08`, the workflow demands that a candidate come with a 1–2 page derivation of a closed-form limit plus partial proof drafts (`03`, `05`, `07`, `08`) and small $N$ simulations within a single research cycle.
   * **Any conjecture whose mechanism and partial cases can be drafted in one afternoon using off-the-shelf tools (branching martingales, Gaussian interpolation, Raychaudhuri, Poincaré) is by construction a B/C-tier paper-scale conjecture.** S-tier questions emerge precisely where standard toolkits hit a named **structural barrier**.

---

## 2. Independent Re-Calibration of Candidates `01`–`08`

| Candidate | Self-Grade | Independent Grade | Honest Structural Assessment |
|---|:---:|:---:|---|
| **07** (Hidden sections vs denoising $W_2$ threshold) | A | **B+ (potential A-)** | **Strongest in portfolio.** Canonical object (arbitrary isotropic log-concave laws), sits on the main highway of KLS / Bourgain slicing / Eldan stochastic localization, and equates rigid geometric sections with soft heat-flow posteriors up to $l=o(n)$. Needs external conditional corollaries to reach solid A. |
| **08** (Hard-sphere single-velocity survival curve) | — | **B- / B** (B+ if upgraded) | Mathematically rigorous branching analysis (`trees.md`) and probes the post-Deng–Hani–Ma $t\asymp \lambda^{-1}\log N$ frontier. Held back by **observable fragility** (zero-tolerance trajectory identity collapses to $0$ at $t=0^+$ for any smooth potential) and being a terminal prediction rather than a hub axiom. |
| **01** (Single-deletion pivots $\le C\cdot\mathrm{VC}$) | B / C | **B- / C+** | Primordial, zero-scaffolding statement, and possesses a genuine **conditional implication** (implies finite-domain Linear Sample Compression). Narrowed to one subfield (PAC learning) and vulnerable to recursive counterexamples. |
| **05** (Random projection TV threshold $n^{1-1/d}$) | B | **B- / C+** | Clean high-dimensional limit theorem, already mostly proved in draft; an *Annals of Statistics / PTRF* theorem rather than an agenda-redirecting conjecture. |
| **04, 03, 02** (Optical phase-volume & radiation entropy) | B | **C / C+** | Heavy model scaffolding (asymptotically flat + collisionless massless Vlasov + no-cut double cones + bespoke weight $W(x,n)^{-3}$). Focused PDE/geometry inequalities. |

---

## 3. Five Necessary Signatures of an A+ / S-Tier Conjecture (Operational Scorecard)

Before promoting *any* future candidate `09+` above B-tier, require it to pass at least **4 of these 5 structural gates**:

1. **Conditional Avalanche Test ("Assuming Conjecture X, then..."):** Name **at least 3 previously open problems or non-trivial theorems in at least 2 distinct fields** that follow *rigorously as corollaries* if X is assumed as an axiom (model: *Khot's Unique Games Conjecture, 2002* — the gold standard of a modern human-proposed A+/S-tier conjecture).
2. **Primordial Object Invariance (Zero Bespoke Scaffolding):** Stated on universal objects (integers/polynomials, general convex bodies, Boolean circuits/proof systems, ergodic Hamiltonian/Markov flows, algebraic varieties) — invariant under smooth perturbations, coordinate changes, and encoding choices.
3. **Alien-World Dictionary:** Connects two genuinely different mathematical languages (e.g., *algebraic degree / cohomology** $\leftrightarrow$ **statistical / algorithmic complexity*; *ergodic mixing / Lyapunov spectrum** $\leftrightarrow$ **arithmetic or topological obstruction*), not merely a microscopic model and its own mean-field tree.
4. **Cryptomorphic Avatars ($\ge 3$ genuinely distinct equivalent forms):** Equivalent reformulations in different subfields (not just an ANOVA/moment rewrite of the same indicator variable).
5. **Explicit Barrier Diagnosis:** Explains *why* current standard methods (coupling, concentration, spectral gap, relativizing/natural arguments, finite-time Lanford trees) provably fail at the critical threshold.

---

## 4. Recommended Workflow Redesign for `09+`: "Backward Bottleneck Distillation"

Stop running **Forward Toy-Modeling** (**pick a physical/statistical setup $\to$ compute a limiting curve $\to$ simulate**). Switch to **Backward Bottleneck Distillation** — the actual historical method behind Riemann (1859), Cook–Levin (1971), Thurston (1982), and Khot (2002):

1. **Phase 1 — Map a Shared Impasse Across Two Fields (No Conjecture Yet):**
   Select an area where 5–10 major open problems are stuck on what smells like the *same* missing principle. High-potential 2026–2030 zones:
   * **Zone I (Computation $\leftrightarrow$ Statistical Physics / High-Dimensional Inference):** Is there a **universal geometric/algebraic invariant** predicting the exact **Computational-Statistical Gap** across planted clique, tensor PCA, sparse spiked models, and cryptographic average-case hardness (an "NP-completeness / UGC dictionary" for average-case statistical inference beyond low-degree polynomials)?
   * **Zone II (Proof Complexity $\leftrightarrow$ Learning & Circuit Lower Bounds):** A sharp structural duality between **efficiently learnable / compressible concept classes** and **short propositional/algebraic refutations** (turning meta-complexity into an equivalence principle).
   * **Zone III (Deterministic Chaos $\leftrightarrow$ Spectral / Operator Theory):** Why can't mathematics prove positive metric entropy (Sinai-type chaos) for almost *any* smooth generic Hamiltonian system (even the standard map!) while random perturbations are trivial? What exact operator-theoretic / topological invariant separates KAM islands from positive-measure chaos?
   * *Zone IV (Upgrading `07` into a True Master Principle):* Can `07` + Eldan stochastic localization + KLS be unified into a single **Universal Information-Geometry Equivalence** predicting *when* linear/algebraic constraints on high-dimensional measures become indistinguishable from entropic/heat-flow tiltings — with KLS-type or slicing-type bounds emerging as 5-line corollaries?

2. **Phase 2 — Prove the Reduction Network *Before* Naming the Conjecture:**
   Just as Riemann proved the Explicit Formula *first** (cornering prime error onto $\mathrm{Re}(\rho)=1/2$) and Raghavendra proved **first* that UGC implies optimal SDP approximability for all CSPs: **spend 70% of the mathematical effort proving unconditional reductions `Conjecture X ==> Consequence A, Consequence B, Consequence C`** across separate problems, rather than trying to prove `Conjecture X` itself on toy cases!

3. **Phase 3 — Strip Scaffolding Until It Breaks (Minimal Counterexample Annealing):**
   Delete every technical hypothesis one by one until a sharp counterexample appears (as done well between `06` and `07`), leaving only canonical mathematical objects.

4. **Phase 4 — Adversarial Barrier & Redundancy Audit:**
   Verify that (a) X is not already implied by a standard folklore heuristic in one subfield, and (b) X genuinely requires crossing a known proof barrier.
