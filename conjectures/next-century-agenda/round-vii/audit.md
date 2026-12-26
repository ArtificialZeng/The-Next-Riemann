# Round VII — adversarial retrospective and admission audit

**Date:** 27 December 2026 (UTC+08). The research owner's critique of Round VI (PR #16) is incorporated here without rewriting the frozen historical manuscripts. We distinguish proven obstructions, unresolved gaps, and judgments of impact. The response is to change the underlying mathematical object, not merely to demand a better bound.

## 1. FSDGU: complete slope obstruction, compactness gap, conceptual ceiling

### 1.1 Unconditional theorem (strengthens the previous K3 test)

Let $S$ be any smooth connected projective surface with polarization $H$ over an algebraically closed field of characteristic zero, and $E$ any slope-stable vector bundle. Tensoring by $K_S$ preserves slope stability. With $\deg_H K_S=K_S\cdot H$,
$$
\mu_H(E\otimes K_S)=\mu_H(E)+K_S\cdot H.
$$
If $K_S\cdot H<0$, a morphism $E\to E\otimes K_S$ must vanish by stability (the semistable slope inequality). Serre duality then yields $\operatorname{Ext}^2(E,E)=0$, in particular its trace-free part vanishes. If $K_S\cdot H=0$, the two stable bundles have the same slope and rank. Any nonzero morphism is an isomorphism by stability (its image cannot be a proper lower-rank subsheaf of the target, and the equal-slope stable objects lie in the usual stable category; for equal rank, any possible codimension-two cokernel also vanishes since determinant is a nowhere-vanishing section after the slope-zero divisorial test and the bundles are locally free). Therefore the Hom space has dimension at most one (if nonzero, choose an isomorphism and use simplicity of $E$). By Serre duality
$$
\dim \operatorname{Ext}^2(E,E)_0\le1.
$$
The trace splitting in characteristic zero identifies the dual of the trace-free obstruction with the trace-free twisted Hom summand. If $K_S\simeq\mathcal O_S$, simplicity makes that summand zero, recovering the K3 test. If the canonical class is merely numerically trivial, it falls in the equality case (including the possibility of a nontrivial canonical torsion line bundle). This argument in fact covers **every** polarized surface with $K_S\cdot H=0$, not only numerically trivial canonical class.

The derived point $Z_q$ of Round VI, with coordinate cdga the exterior algebra on $q$ degree-$-1$ generators and zero differential, has $q$-dimensional obstruction cohomology; multiplying by a projective space does not alter the degree-one tangent cohomology. Consequently all $K_S\cdot H<0$ backgrounds fail already for $q=1$, and all equality backgrounds fail for $q\ge2$. A universal surface, if any, must have
$$
K_S\cdot H>0.
$$
This necessary condition is not sufficient and does not by itself force general type (for example one must distinguish positivity of this intersection from Kodaira dimension and minimality). It is independent of rank, charge, and metric. It complements the heat kernel rank obstruction rather than replacing it.

### 1.2 Compactness and bubbling are unresolved

The Round VI model $C\times\mathbb P^1$ with zero discriminant works even though it is entirely unobstructed: for a product polarization with dominant curve-direction coefficient and $K_S\cdot H<0$ it falls directly under the vanishing theorem; more generally the special zero-discriminant moduli there has vanishing obstruction by Künneth regardless of the product polarization. It does not demonstrate a single obstructed proper stable locally free component on a viable universal background with the required arbitrarily large obstruction.

The locally free locus in the Gieseker compactification is generally open, not closed. A family can acquire point singularities (the algebraic counterpart of loss of instanton charge to Uhlenbeck bubbling) or cease to be stable. An open-and-closed component inside the locally free stable locus is not thereby proper. To realize a projective target it must avoid both boundaries, for all degenerating families. There is no such argument in Round VI, nor in the rank estimate. The existence of classical realization results on varying surfaces is not a proof for a fixed surface, and nothing here asserts that *all* obstructed compact components are impossible.

### 1.3 Why the FSDGU program is not continued as the central target

Even a successful global derived universality construction can be wildly noncanonical. A noncanonical projective direct-factor realization of a motive does not calculate it, create a functorial correspondence, or resolve Hodge, Langlands or mass gap. This is the Murphy-type antirigidity ceiling. Round VI correctly labeled the quantum and motivic nonimplications, but the new higher standard requires an intrinsic identification rather than existence of a realization. FSDGU remains an archived speculative impact nomination, not a new candidate in Round VII. We do not retroactively upgrade it or assert it has been disproved.

## 2. QPT: a precise cancellation-method obstruction

The older positive transport conjecture did not show that a finite positive Nash scissors monoid is cancellative. Passing to its Grothendieck group formally cancels a summand, but this does not supply a direct positive transport. Infinite orbit-tracing may be legitimate in measurable dynamics, not in a finite chart certificate.

The following exact example illustrates the gap, including after stabilization. Work with open interiors of disjoint rectangles and ignore their null boundaries:
$$
W=(0,1)^2,\quad K=(2,3)\times(0,1/2),\quad
L=(4,9/2)\times(0,1).
$$
There is a three-chart algebraic positive bijection of $K\sqcup W$ to $L\sqcup W$:

* $K\to W_{\rm top}$, $(x,y)\mapsto(x-2,y+1/2)$;
* $W_{\rm left}\to W_{\rm bottom}$, $(x,y)\mapsto(2x,y/2)$;
* $W_{\rm right}\to L$, $(x,y)\mapsto(x+7/2,y)$.

Each chart has Jacobian determinant one; the source pieces and target pieces are disjoint modulo boundaries and cover their respective domains modulo null sets. Attempt to cancel $W$ by tracing any point of $K$ through the shared region until it reaches $L$. For $2^{-(n+1)}<x-2<2^{-n}$ ($n\ge0$), this first-exit map is
$$
(x,y)\longmapsto(7/2+2^n(x-2),\,2^{-n}(y+1/2)).
$$
There are infinitely many strips of positive area with distinct constant $x$-derivative $2^n$. No finite set of connected open Nash charts can agree with this map modulo null sets: on any connected chart meeting one strip in an open set, continuity and the analytic identity theorem make its $x$-derivative identically $2^n$, so it cannot agree on an open subset of another strip. A finite chart list cannot cover all the strips modulo null sets. Crossing by a unit interval leaves the same obstruction for this first-exit map times the identity.

This **does not disprove cancellation in the actual positive monoid**: these particular $K,L$ have a direct affine determinant-one bijection. It disproves the tempting argument that cancelling a given finite positive dissection by iterating its own maps necessarily gives another finite positive dissection. It is a more precise obstacle than an abstract analogy with semiring noncancellation.

The second gap is fixed stabilization: arbitrary signed integral identities via Stokes, pullbacks and higher-dimensional geometric relations have not been shown convertible to exactly one common interval factor and finite positive maps. Legendre-type and other higher-dimensional period identities are natural attack instances, not known counterexamples here. In particular neither the failure of the naive cancellation algorithm nor the compact-piece extension gap in Round VI proves that no alternative positive maps exist.

QPT is also a quantitative restricted formulation of the inherited [Cresson–Viu-Sos geometric KZ problem](https://www.numdam.org/articles/10.5802/jtnb.1204/). It provides no equivalence to Grothendieck's period conjecture or theory of motivic Galois groups. It is not the independent canonical navigation principle called for now. Archive it unchanged rather than rebrand it once more.

## 3. Round VII selection: one target, not a padded list

Candidate: [Coefficient-Space Spectral Current Duality](coefficient-spectral-current.md). The finite algebraic zero-divisor current and the infinite von Neumann determinant current are canonically defined on one coefficient space. Unlike FSDGU they are not unspecified embeddings; unlike QPT the target is not a stronger bound or fixed stabilization for an inherited conjecture. It is a different geometric object devised after a major old pointwise law has been falsified. This is admittedly adjacent to that major program, not a claim of originality of its parent concepts.

| Gate | Decision and evidence |
|---|---|
| Canonical rigidity | Positive closed current in a fixed projective hyperplane class, independent of auxiliary norm, with exact projected height equivalence; group inclusions and tensor identities make the infinite object natural. Conjectured uniqueness for all residual chains. |
| Strict precise predictions across ≥3 fields | Projective divisor-current convergence and averaged Brown spectra (complex geometry and operator theory); Lelong-number identification with $\ell^2$-Betti numbers (topology, unconditional); phase-augmented entropy approximation (dynamics, conditional proof using full Ronkin convergence and Hayes). No Clay problem implication asserted. |
| Stronger negative law | Pointwise determinant approximation failed in December 2026. Even averaged convergence on a two-complex-dimensional tied coefficient family fails uniformly on an open set. |
| Nontrivial positive models | Entire coefficient spaces for abelian groups, any rank and chain; nonabelian Heisenberg three-coefficient model with explicit height; infinite-lamp group full three-coefficient model on every residual chain, including restrictions from Baumslag group. |
| Dated literature | Kammeyer revision Dec 22, 2026; Shiwei Chen preprint Dec 18 claiming fixed-element arbitrary cluster sets, expressly not independently verified here; Boschheidgen 2024 Brown-measure failure and classical Deninger/Li–Thom/Hayes machinery credited. Independent priority review remains. |
| Kill path | A persistent integrated logarithmic deficit on the *full* independent coefficient space, equivalently a failure of the single scalar height; tied families do not refute the statement. |

**Rating:** SSS*-track speculative impact nomination only. The mathematical bridges are exact, but the central law has no general proof and does not settle an unsolved Clay problem. The strongest claim is a potentially enduring independent spectral-geometry replacement after the failure of an older major law; it has not been established as Millennium-grade, let alone SSS+. QLPE in Round IV remains the strongest explicit hardness reduction. This round does not use count of finite checks as a level proxy.

## 4. Other researched directions, excluded from nomination

**Arithmetic torsion-pressure corridor.** For an abelian variety over a number field, consider prime averages of powers of $\ell^n$-torsion counts in reductions and then their normalized logarithmic growth as $n\to\infty$. Chebotarev identifies each inner limit with an integral of Smith valuations on the $\ell$-adic Galois image. The non-CM elliptic case provides a clean calculation: Serre open image reduces to open subsets of $\operatorname{GL}_2(\mathbb Z_\ell)$. Write $g-I=\ell^a B$, with $B$ primitive, determinant valuation $b$; Smith values are $a,a+b$, and on primitive determinant strata the local density is comparable to $\ell^{-4a-b}$ because some entry is a unit. Optimizing the exponent after division by $n\log\ell$ gives
$$
P(s)=\max_{u,v\ge0}\{s[\min(1,u)+\min(1,u+v)]-4u-v\}
=\max(0,s-1,2s-4),\quad s\ge0.
$$
The extremal regimes can all be achieved in a fixed small identity neighborhood of the open subgroup; finite index bounds the complementary measure from above. After simultaneous log resolution of the minor ideals of the representation minus identity, analogous local optimizations depend on determinantal multiplicities, log discrepancies and rational $\ell$-adic strata. This is too close to standard valuation and [Igusa/motivic zeta machinery](https://math-tsumura.fpark.tmu.ac.jp/Nicaise.pdf). Moreover, the regular Artin pair rejected in Round VI shares even the Smith data distributions of all individual elements, because its elements have matching cycle types. Pressure alone cannot identify the noncommutative tensor category. Comparing a full pressure rule for $\ell$-adic image with the Mumford–Tate group also risks merely recasting the existing Mumford–Tate conjecture. We reject it as a mother-law nomination, not as a calculation.

**First-Postnikov-obstruction energy corridor.** For a fixed smooth boundary datum into a compact connected vacuum manifold, the first failed relative Postnikov extension suggests a canonical energy exponent: $\varepsilon^{k-p}$ for $p>k$, $\log(1/\varepsilon)$ at $p=k$, bounded at $p<k$. Radial extension on cell skeleta gives corresponding upper bounds; generic perturbed skeleta and multiscale smoothing provide a plausible route to matching lower bounds for arbitrary smooth data. A fully explicit local positive calibration is the hard-constrained annulus for a $k$-dimensional disk with non-null meridional class $\alpha$: the least angular $p$-energy in that class, times $\int_\varepsilon^R r^{k-1-p}\,dr$, is the exact infimum (slice lower bound, radial extension upper bound). The stronger universal-coefficient law for $p>k$ is immediately false: replacing $W$ by $cW$ changes $\varepsilon$ to $\varepsilon c^{-1/p}$, hence a nonzero power-law coefficient scales by $c^{(p-k)/p}$. Existing [supercritical sphere-energy limits](https://epubs.siam.org/doi/10.1137/S0036141004443981), [Sobolev trace/topology work](https://arxiv.org/abs/2101.10934), and [recent critical Ginzburg–Landau limits](https://arxiv.org/abs/2605.04442) are close. The general exponent argument was screened as a provisional possible theorem, not presented as a new major open problem; the remaining exact nonabelian critical coefficient is closely related to known variational questions. It therefore fails the request for an independently new century-level canonical duality and is not counted. In particular no full general lower bound or Gamma-limit is claimed as an established new result by this audit.

Neither excluded direction is hidden in a new official candidate. A single strong structural law is preferable to relabeling three plausible research projects.

## 5. Tests and integrity

The script in this edition checks exact special identities: a prime-power Weyl determinant polynomial (cyclotomic reduction), the logarithmic height calculation, the primitive-block deficit, a finite cyclic weighted shift including a wrap phase, Lelong multiplicity for a diagonal example, and the cancellation affine Jacobians / exit formula. These are small targeted calibrations for actual arguments, not universal tests or formal verification. All arguments depend on stated established tools where indicated. None of the conjecture, the referenced contemporary preprints, or their historical rank is certified by passing a script.
