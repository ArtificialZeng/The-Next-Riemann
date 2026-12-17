# How we choose the next question

**Research decision, 18 December 2026.** We have let a promising calculation choose the next problem too often. Three questions followed light and gravity. Three more followed random observation. The work produced two proposed proofs and one withdrawal. It has yet to identify a principle with consequences on the scale of the Riemann hypothesis.

The first test concerns both the size and the shape of a random section. At the same time, we need to put ideas from unrelated areas in direct competition with that law. The project has no target number of conjectures.

## 1. Test 07 against actual sections

**Progress.** A [new proof draft](conjectures/hidden-sections/blocks.md) addresses both cube limits and the two-block test at fixed cloud size. Its main step compares the realized variance before and after restoring a few hidden coordinates. Check equations (3) and (4) and the transfer between nearby row counts. The genuinely growing cloud and globally dependent inputs remain the distinguishing tests. The original targets follow.

Take an even-dimensional cube with coordinates between $-\sqrt3$ and $\sqrt3$. Choose a uniform point and pass a randomly oriented half-dimensional plane through it. Draw two independent uniform points from the section. The leading proposal predicts two observable numbers from a one-dimensional noisy channel.

| Quantity | Predicted limit | What would change the decision |
|---|---:|---|
| Expected squared distance divided by twice the dimension | 0.4736716316804… | A different limit rules out even the proposed radius law. |
| Expected average of fourth powers of coordinate differences | 2.801774117217… | A different limit with the right radius would isolate a failure of shape. |

[The calculation](conjectures/hidden-sections/cube.md) bounds only the predictions. To test them directly, expose the Gaussian measurement matrix one column at a time. Rotate the readings so one row contains the selected coordinate. The other rows constrain only the remaining coordinates. Determine whether the unseen contribution to the last row is Gaussian at a predictable variance after the other readings are known. The difficult step is proving that this variance concentrates, or replacing concentration with a closed equation for its possible limits.

The next adversarial case couples two large blocks through a shared convex constraint. Compare their posterior variances separately. Correct total variance can hide opposite errors. For a genuinely growing cloud, look for a statistic with bounded sensitivity to normalized displacement that sees a difference when the number of points is $\lfloor n^{2/3}\rfloor$.

**Decision.** Withdraw the universal claim on one valid counterexample. If a known theorem already gives the two cube limits, cite it and move immediately to dependent blocks or growing clouds. If only the scalar law survives, retain that narrower result under its own name. Reproducing additional decimal places has no bearing on the ranking.

## 2. Compare three independent starting points before naming 08

We will begin with phenomena that need an explanation. These are questions for investigation. None has an assigned conjecture number.

| Starting point | First comparison | Reason to abandon this formulation |
|---|---|---|
| **Mathematical learning.** How much can a local change force a global model to reorganize? | Compare the single-deletion problem in [01](conjectures/01-single-deletion.md) with the recursive families used in [stable compression lower bounds](https://arxiv.org/abs/2612.23478). Track whether a lower bound survives when predictions outside the family are allowed. | The argument needs simultaneous deletion or predictions inside the family. Neither restriction belongs to 01. |
| **Dynamics.** Which features of an irreversible law can be recovered from repeated observations of reversible motion? | Compare the same coarse observable in a periodic system, a mixing system and a product of the two. Require a prediction at two observation scales that survives a change of coordinates. | The proposed invariant is already determined by the entropy rate, or it changes under a harmless relabeling. |
| **Geometry and inference.** Do sharp constraints leave a universal trace even when coordinate independence disappears? | Match the full denoising curve as closely as possible for two very different bodies. Seek a discrepancy in a geometric quantity predicted by [07](conjectures/hidden-sections/07-sections.md). | The only distinction uses the hidden instrument, or a perturbation of vanishing normalized transport cost. |

For each viable proposal, record the closest published statement, a precise difference, two consequences that can be checked independently, and an example that could kill the idea. Before choosing a favorite, state what would remain valuable if the answer were negative. A kernel of a new theory is more valuable here than a long sequence of improved constants.

## 3. Separate mathematical review from the search for direction

| Item | Next check | Reason to reopen the research question |
|---|---|---|
| [04](conjectures/geometry-of-light/guide.md) | Try to eliminate the extra neighborhood assumption in the [one-cone estimate](conjectures/geometry-of-light/collar.md). | A genuinely nonspherical obstruction or an argument that works without the added hypothesis. |
| [05](conjectures/projections/review-map.md) | Audit the tensor contraction estimates, the exceptional rows and the removal of noise separately. | A specific gap that changes the predicted decision curve. |
| [03](conjectures/geometry-of-light/gap.md) | Audit the three rectangles and their endpoints in both time directions. | A failure in the scattering class or a derivation with consequences beyond spherical symmetry. |
| [02](conjectures/02-light.md#a-prediction-you-can-draw) | Change the separation of two operating windows while keeping energy and total operating time fixed. | A change to the proposed leading coefficient. |
| [06](conjectures/hidden-sections/separation.md) | Audit which background quantities the observer can compute. | An error in the separation would require a new status decision. The original conjecture remains withdrawn meanwhile. |

## 4. What earns the first position?

The front page orders questions by **potential mathematical reach**. Within one tier we prioritize the most informative next test. Confidence in truth, amount of code and time already spent do not determine the tier.

* **C** would settle a focused question.
* **B** would advance a central question in one field.
* **A** would connect fields through a transferable law with separate, falsifiable consequences.
* **S** requires evidence that a foundational principle actually redirects other research. No entry has earned it.

A candidate for the highest tier should have an economical statement, demonstrate that it organizes previously separate phenomena, and risk predictions in at least two independent settings. Before raising a rating, publish the implications, search for equivalent formulations, record the strongest failed attack and identify what still requires outside scrutiny. An AI assessment alone cannot establish historical stature.
