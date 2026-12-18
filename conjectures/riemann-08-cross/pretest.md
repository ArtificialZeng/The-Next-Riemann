# Can one assign an influence to an initial condition before choosing its alternative?

18 December 2026. Test conditional on the hard sphere setting of 08. This question, extension and test specification are recorded before examining any multi-copy run. It is stronger than a distribution for a single pair. The frozen single-pair question is unchanged.

Take finitely many labeled sites, with a finite list of at least two independent Gaussian velocities at each, and all other data shared. Construct one gas for every selection $x$ of one velocity at each site. The same alternative at the same site means exactly the same initial velocity. Let $S _ {xy}$ be the exact fraction of histories agreeing at time $t$ in worlds $x$ and $y$. I propose simultaneous convergence over all pairs and all finite lists of centered times to

$$
S _ {xy}((\log N+s)/\lambda)\Longrightarrow
\Phi(e^s D _ {xy}/c),\qquad
D _ {xy}=\sum _ {i:x_i\ne y_i}\frac{W _ {i,x_i}+W _ {i,y_i}}{2}.
$$

The $W _ {i,a}$ are independent with the forward law of 08. They are indexed by initial alternatives, not by comparisons. Equality of all choices gives the constant one. The same random array governs the entire experiment. The physical constants and $\Phi$ are exactly as in the original proposal. The velocity-conditioned version uses the corresponding conditional forward weights. A common schedule of first influence within several pairs may persist even though their actual late trajectories differ.

**Mechanism at risk.** At very low density of disagreements a velocity present only on a subset of worlds hits a shared trajectory. Two outgoing branches carry that subset and the unchanged path in the other copies carries its complement. These are the two sides of the same cut of the set of worlds. If later interactions only change the deterministic saturation curve, the early weight assigned to that cut should reappear in every pair it separates. Interaction at positive density, inherited correlations, or a response depending on the other initial choices could destroy this property. Neither 08 nor the early-time theorem implies it.

## Preregistered local comparisons

Use two sites with four choices $a=0,1,2,3$ and two choices $b=0,1$, hence eight worlds. In each trial compute $R _ {xy}(q)=\exp(-14.7338911\thinspace T _ {xy}(q))$ at fractions $q=0.8,0.5,0.2$ of exact survivors. The common normalization cancels from all comparisons. Using a rounded value of $\lambda$ in finite computations tests a local approximation. Mathematically the tests use the exact rate. If the exponent is wrong by a fixed amount, relative clock ratios are raised to a power, possibly invalidating exact additivity. At the theoretical exponent $N R _ {xy}(q)c\Phi^{-1}(q)$ has limit $D _ {xy}$.

Let $H _ {ij,b}=R _ {(i,b),(j,b)}$, $V_i=R _ {(i,0),(i,1)}$, and $X _ {ij}=R _ {(i,0),(j,1)}$, $i\ne j$. Use the discrepancy $d(u,v)=2|u-v|/(u+v)$ for positive values. Average each family of discrepancies **within a trial first**. Then report averages and standard errors across trials. The primary level is $q=0.5$.

1. **Context.** Compare $H _ {ij,0}$ with $H _ {ij,1}$ and $V_i$ with $V_j$ for all $i<j$, equally weighted. These involve different pairs of worlds, with the same intervention but a changed background.
2. **Composition.** Predict $X _ {ij}$ by $H _ {ij,0}+V_j$ over all 12 ordered unequal choices. This path of two edges goes through $(j,0)$. A stronger test removes the shared endpoint by using $H _ {ij,1}$ and $V_k$ with $k$ distinct from both. The latter horizontal still uses an endpoint, but the vertical uses neither. Report both.
3. **Choice.** At fixed $b$, the three opposite-edge sums $H _ {01,b}+H _ {23,b}$, $H _ {02,b}+H _ {13,b}$, $H _ {03,b}+H _ {12,b}$ should all agree. Average over all three comparisons at each of the two levels of $b$. This prediction would fail for some weighted Hamming geometries that assign an independent cost to each *pair* of velocities.

**Negative controls.** Break the trial association by cyclically shifting the second context term by one trial, both summands of the composition prediction by one trial, and the second sum in each choice comparison by one trial. This preserves one-pair marginal scales. It is descriptive and does not produce independent replicates or a significance test. A separate control compares each $X _ {ij}$ with the maximum of the two single effects instead of their sum. A constant relative bias in composition at increasing size, large context residuals in the absence of precision errors, or choice residuals as large as after breaking associations would all threaten the proposed geometry.

Use N = 256, 1024, 4096, 16384 with 160, 96, 48, 20 trials respectively, random seeds 992181 through 992184. Use a horizon of 1.7, retain all thresholds and report any censored trials. The target is smaller discrepancies for all three primary comparisons at the largest size than the smallest, and smaller than the broken controls at the largest size. A finite departure is information, without a verdict on an asymptotic claim. Additional diagnostics are exploratory. No extrapolation based on fitting a power law.
