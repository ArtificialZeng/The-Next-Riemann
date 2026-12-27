# A critical zero pinches the graphon deformation even for complete bipartite graphs

**Status:** supporting complex critical-scaling derivation in a classical bipartite Curie–Weiss model. No claim of novel mean-field universality. It tests a universal fixed-width graphon deformation bridge on a strictly positive, regular, non-rank-one graphon and a Sidorenko class already known to satisfy positivity.

Let σ(x)=±1 on the two equal-measure halves of [0,1] and W(x,y)=exp(σ(x)σ(y)−1), taking values 1,e^{-2}. This is a regular symmetric rank-two positive kernel. For H=K_{n,n},

    t(H,W^{β/n})=exp(−β n) Z_n(β),
    Z_n(β)=E exp(β S_n T_n/n),

with S_n,T_n independent sums of n uniform ±1 spins. The nonzero factor exp(−βn) does not affect zeros. In the high-temperature disk |β|<1, Z_n tends locally uniformly to (1−β²)^{-1/2}: the usual CLT gives the Gaussian product expectation, and uniform integrability on compact subdisks follows from the subgaussian bound E exp(tS_n/√n)≤exp(t²/2), conditioning and a Gaussian exponential integral. This is a nontrivial easy region, but it cannot be continued through β=1 by a fixed tube.

**Exact complex critical limit:** locally uniformly for z∈C,

    n^{-1/4} Z_n(1+z/√n) → (2π)^{-1/2} ∫_R exp(−u⁴/6+z u²) du.    (1)

Proof: with s,t the two spin sums, define u=(s+t)/(2 n^{3/4}), v=(s−t)/√n. Their lattice has cell area 4/n^{5/4} in (u,v). Stirling's formula gives for central values |s|,|t|≤n/2 the product probability approximately 2/(π n) times exp(−n I(s/n)−n I(t/n)), with prefactor tending to that on each compact (u,v). Here I(m)=((1+m)log(1+m)+(1−m)log(1−m))/2 = m²/2+m⁴/12+O(m⁶). Add the interaction at β=1+z/√n. The quadratic cancellation gives −v²/2, quartic terms tend to −u⁴/6, and the shifted β term tends to z u². On |z|≤M and the central region, the expansion I(m)≥m²/2+m⁴/12 gives an integrable normalized Riemann-sum bound C exp(−v²/4+M u²−u⁴/6) for sufficiently large n (since |st|/n^{3/2}≤u²+v²/(4√n)). For a fixed compact in (u,v) the mesh sizes tend to zero and Stirling errors uniformly vanish. Outside the central region at least one |s|,|t|>n/2, the quartic entropy term is ≥c n, while the perturbation interaction is at most M√n; the Chernoff point bound exp(−n I) and at most (n+1)² terms make that region exponentially negligible. The dominated Riemann-sum argument yields (1), including local uniformity in complex z and the factor (2π)^−1/2 after Gaussian integration in v.

The limiting entire function F(z) on the right of (1) is positive for real z and has at least one nonreal zero. Indeed |F(z)|≤C exp(C|z|²) by completing the square in u². If it were zero-free, an entire logarithm would have real part bounded above by C(1+|z|²); Borel–Carathéodory and Cauchy estimates then force a polynomial of degree ≤2. But F(−r)∼(2r)^−1/2 by u→u/√r and dominated convergence, so log|F(−r)|=−½ log r+O(1), not the real part of any polynomial on the negative axis. Thus choose one zero z₀. Rouché on arbitrarily small circles excluding other zeros, using (1), yields zeros β_n=1+(z₀+o(1))/√n. In the original graphon activity w=β/n these occur at

    w_n=1/n+(z₀+o(1))/n^{3/2}.

Thus the fixed-width tube about [0,1] fails for a strictly positive regular bounded graphon and complete bipartite graphs; even the degree-scaled strip fails at its genuine critical point. These H nevertheless satisfy the real Sidorenko inequality for all nonnegative kernels by two applications of Jensen (condition on one part and then on the other). The complex obstruction is not a Sidorenko counterexample itself. This shows why automatic positive multiplicative zero-freeness from Round XXIV cannot be exported across shared-vertex graphon correlations.

Primary context: [Krasnytska et al., 1510.00534](https://arxiv.org/abs/1510.00534) study complete-graph Fisher zeros and quartic scaling; [Kirsch–Tóth, 1807.05020](https://arxiv.org/abs/1807.05020) and [2102.05903](https://arxiv.org/abs/2102.05903) cover multispecies mean-field fluctuations; [Liu–Sinclair–Srivastava, 1807.06577](https://arxiv.org/abs/1807.06577) relate zero-free domains to correlation decay, with degree restrictions. Our elementary derivation is the specified regular graphon calibration, not a priority claim for Fisher zero critical scaling. The December 2026 [random-lift critical zeros manuscript](https://hexagonmath.org/pdf/2612.06472v1) reports different fixed-degree antiferromagnets; no statement from it is used. See also the separate September 2026 Sidorenko counterexample acknowledged in gowers-profile-nonfaithfulness.md.
