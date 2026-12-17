# Review map · 05 and 06

**Status on 18 December 2026.** [05](05-decision.md) has a complete *proposed argument* on paper and needs independent mathematical scrutiny. [06](06-instruments.md) was withdrawn after a [counterexample](../hidden-sections/separation.md). Neither a proof certificate nor a claim of priority is supplied. The [Chinese overview](README.md) gives a shorter account.

## Minimal route to assess 05

| Order | File | What must survive review |
|---|---|---|
| 1 | [Appell estimate, §2](achievability.md) | Derivative iteration bounds fixed splits of cumulants from Poincaré. For nonidentity covariance the same argument uses the bounded covariance in its base case. |
| 2 | [Compression](compression.md) | Gaussian pairings with partial traces, operator norms for a single compressed slot, and the full tensor remainder C6. The independent Gaussian is used only after projecting the input kernels. |
| 3 | [Noisy comparison](noisy.md) | Truncation at finitely many orders, marked tensor contractions, Gaussian score limits, and the continuity argument preventing unseen complete separation. |
| 4 | [One fresh reading](one-row.md) | Fourier inversion with polynomially small exceptional probabilities, including vector and matrix moments. Gaussian regularization is always at least $n^{-4}$ here. |
| 5 | [Conditional covariance](sections.md) | Upper eigenvalue control uses a one-sided bound and the negative covariance drift. The trace uses a separate mean martingale. The dimension-free log-concave Poincaré input is required for conditional laws. |
| 6 | [Noise removal](removal.md) | Conditional squared Hellinger increments, averaging over nearby sample sizes, and transferring success via ordered experiments. Only the final $n^{-4}$ noise uses a direct shift estimate. |

A failure at any step leaves 05 unproved. An earlier attempted bound of $r^m$ for the expected squared norm of an arbitrary projected $m$-tensor is false on the identity matrix. C1 uses $r^{\lceil m/2\rceil}$ instead. The proof of C8 uses only one compressed slot for each non-covariance vertex. It requires no claim of independence among repeated appearances of the frame.

Two separate routes check narrower cases. [Interpolation](interpolation.md) handles independent blocks even when both alternatives share visible low cumulants. [The exact matrix transform](optimality.md) and [the cutoff argument](truncation.md) handle products against a Gaussian. These routes do not verify the general proof.

After the equal-prior assertion, [continuation](continuation.md), [paths](process.md) and [finite decisions](regret.md) use the separate [attainability argument](achievability.md) for their joint score limits. These are consequences to review separately. They are not used to justify the equal-prior proof.

## How to check the withdrawal of 06

Read [the separation](../hidden-sections/separation.md) first, then [the symmetric extension](../hidden-sections/symmetric.md). The following earlier tests explain which hypotheses matter.

* [The scope note](scope.md) gives a boundary failure and the fixed-order comparison, conditional on the drafts for 05.
* [The oscillating family](oscillation.md) needs the matrix identity from §2 of [the transform](optimality.md) and the concentration argument from §4 there, together with the Gaussian result in [Chatterjee, Theorem 2.2](https://arxiv.org/pdf/0705.1224#page=7). It does not depend on the proposed general proof of 05. Check the sign symmetry in the averaged likelihood products, the exceptional-frame probability at each fixed degree and the two matrix tails. The estimates are asymptotic. No experiment in exponentially large dimension is reported.
* A valid refutation must keep isotropy, log-concavity, fixed finite label count, vanishing fraction and the exact noise calibration. A discrepancy only at a fixed positive measurement fraction or with uncalibrated noise supplies a boundary example.

## Reproducibility

Run the following in the extracted folder with Python, NumPy and SymPy.

~~~sh
python3 verify.py
python3 review.py
~~~

Compare with [checks.txt](checks.txt) and [review.txt](review.txt). The first script checks the original finite algebra and a small Monte Carlo diagnostic. The second tests exact coefficients, finite exponent inequalities, two telescoping sums, one mixed sine identity and a scalar matrix integral, and evaluates analytical formulas. Neither program evaluates the supremum over all classifiers. Neither validates a proof by execution. [Literature checks and dependencies](sources.md) state the search boundaries.
