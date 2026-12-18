# Reproduce the calculations

Use Python 3.13.5 in a clean virtual environment. The recorded environment used the versions in [requirements.txt](requirements.txt). Run from the repository root.

~~~sh
python -m pip install -r checks/requirements.txt
python checks/replay.py
~~~

To select a specific entry, pass its ID, such as `python checks/replay.py 10`, `python checks/replay.py 09`, or `python checks/replay.py 08`. Shared checks run once. The runner compares each program's standard output byte for byte with its committed record and prints any diff without overwriting records. Entries below are listed in impact-ranking order.

| Rank & ID | What the programs check | What remains outside the programs |
|---|---|---|
| **1 · 10** (`S*`) | [192-bit Arb Rayleigh certificates for implicit cubic-root & elliptic quantifier kernels at $p=1009$](../conjectures/local-square-root-law/certify_06.txt), [exhaustive verification of $6.20 \times 10^{10}$ subset triples through $p=13$](../conjectures/local-square-root-law/variance_05.txt), [degree-8 $\mathbb Q(\sqrt 2,\sqrt 3,\sqrt 5)$ convolutions up to $p=1,000,081$](../conjectures/local-square-root-law/verify_07.txt), [384-bit Arb 3-term unit-equation lifts](../conjectures/local-square-root-law/units_small_08.txt), and [local submatrix stable-rank profiles through $p=1009$](../conjectures/local-square-root-law/verify_09.txt) (companion records: [degree-16 $g=32{,}768$ pure-unit convolutions at $p=4{,}001{,}639$](../conjectures/local-square-root-law/units_mod_08.txt) & [686,308 Arb subgroup spectra](../conjectures/local-square-root-law/local_law_05.txt)) | Hereditary submatrix bound $\inf_{\operatorname{rank} D\le r}\Lambda(K-D) \le p^{o(1)}$ as $p\to\infty$ and moderate-$(X,Y)$ $d\asymp\log p$ tower asymptotics |
| **2 · 09** (`A+`) | [241 non-uniform Löwner–Heinz recovery checks + 24 180-bit Arb interval certificates](../conjectures/distance-and-decoherence/replay_04.txt), [501 critical pairs + 150 complex-matrix regressions for Obstruction Theorem `(T)`](../conjectures/distance-and-decoherence/check_obstruction.txt), and [192-bit Arb anisotropic / Pauli block-duality checks](../conjectures/distance-and-decoherence/local_entropy.txt) | Asymptotic upper bound $F_n(\delta,p) \le [1-h(\delta)-h(p)]_+ + o(1)$ in the open noise window $(p_*(\delta),\, \frac12 - \sqrt{\delta(1-\delta)}]$ |
| **3 · 07** (`B+`) | [Gram matrix moments](../conjectures/hidden-sections/checks.txt) and [interval arithmetic for the two cube section predictions](../conjectures/hidden-sections/cube.txt) | Growing clouds $l_n \to \infty$ with $l_n = o(n)$ on general isotropic log-concave laws |
| **4 · 08** (`B`) | [SHA-256 package digests, local markdown links, 1,314 paired hard-sphere gas runs, 124 quad-precision replays, tube overlap integral & tape check](../conjectures/hard-spheres/verify.txt), plus [Rayleigh lower bound `14.72656` & Jensen width counterexample](../conjectures/hard-spheres/review-checks.txt) | Rigorous derivation of the dual branching limit and recollision control from deterministic Newtonian trajectories |
| **5 · 04** (`B`) | [Geometry](../conjectures/geometry-of-light/checks.txt), [stress](../conjectures/geometry-of-light/stress_checks.txt), [sharp estimates](../conjectures/geometry-of-light/sharp_checks.txt), [coupling](../conjectures/geometry-of-light/coupled_checks.txt), [flux](../conjectures/geometry-of-light/flux_checks.txt) and [propagation](../conjectures/geometry-of-light/propagation_checks.txt) | The global slice-independent ray inequality without collar assumptions |
| **6 · 05** (`B`) | [Finite algebra and simulations](../conjectures/projections/checks.txt), [coefficients and comparisons](../conjectures/projections/review.txt) | Asymptotic optimal risk across all classifiers |
| **7 · 01** (`B`) | [Exhaustive single-deletion verification](results.txt) for all 65,535 nonempty four-point families up to symmetry, plus selected examples | Universal $O(d)$ improper single-deletion bound on arbitrary finite domains |
| **8 · 03** (`B`) | [Ideal two-shell encounters](gravity/shells.txt) and [null-rectangle constants](../conjectures/geometry-of-light/checks.txt) | Smooth time-symmetric scattering solutions |
| **9 · 02** (`B`) | [Spacetime geometry and wave-packet tests](light/README.md) | Optimization over all admissible operating protocols |
| **06 · withdrawn** | [Moments and observable background correction](../conjectures/hidden-sections/checks.txt), [earlier calibration tests](../conjectures/projections/review.txt) | Full asymptotic proof audit of the background separation |

One record may combine exact interval certificates (`python-flint` Arb/Acb ball arithmetic) with floating-point regression diagnostics; each script labels certified interval assertions explicitly. A matching transcript establishes reproducibility of that computation only.
