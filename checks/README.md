# Reproduce the calculations

Use Python 3.13.5 in a clean virtual environment. The recorded environment used the versions in [requirements.txt](requirements.txt). Run from the repository root.

~~~sh
python -m pip install -r checks/requirements.txt
python checks/replay.py
~~~

To select a question, run `python checks/replay.py 07`. Shared checks run once. The runner compares each program's standard output byte for byte with its record and shows differences. It never replaces a record. Different library versions, floating point implementations and checkout line endings can change the bytes. The light experiments also print hashes of their source files.

| ID | What the programs check | What remains outside the programs |
|---|---|---|
| 07 | [Gram matrix moments](../conjectures/hidden-sections/checks.txt) and [interval arithmetic](../conjectures/hidden-sections/cube.txt) | The two limits on actual cube sections and the general transport statement |
| 04 | [Geometry](../conjectures/geometry-of-light/checks.txt), [stress](../conjectures/geometry-of-light/stress_checks.txt), [sharp estimates](../conjectures/geometry-of-light/sharp_checks.txt), [coupling](../conjectures/geometry-of-light/coupled_checks.txt), [flux](../conjectures/geometry-of-light/flux_checks.txt) and [propagation](../conjectures/geometry-of-light/propagation_checks.txt) | The global ray inequality |
| 05 | [Finite algebra and simulations](../conjectures/projections/checks.txt), [coefficients and comparisons](../conjectures/projections/review.txt) | The limit of optimal accuracy over all classifiers |
| 01 | [Single deletions](results.txt) for all nonempty four-point families up to symmetry, plus selected examples | A universal bound for all families |
| 03 | [Ideal shells](gravity/shells.txt) and [rectangle constants](../conjectures/geometry-of-light/checks.txt) | Smooth scattering solutions in both time directions |
| 02 | [Geometry and packet tests](light/README.md) | Optimization over all admissible control protocols |
| 06 · withdrawn | [Moments and the observable correction](../conjectures/hidden-sections/checks.txt), [earlier calibration tests](../conjectures/projections/review.txt) | The full asymptotic separation argument |

One record may mix exact symbolic checks with numerical illustrations. The individual scripts and notes identify which is which. A matching transcript establishes reproducibility of that run only.
