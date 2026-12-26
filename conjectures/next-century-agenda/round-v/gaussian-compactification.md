# Original — Finite Gaussian Compactification of Product Isoperimetry (FGC)

**26 December 2026 UTC. Origin: Original proposed finite-attainment principle; screening: S* candidate, not SSS.** The central limit theorem, Gaussian isoperimetry and tensorization are classical. This proposes that the exact infinite-product profile can be represented at each fixed volume by finitely many non-Gaussian factors plus a single diffuse Gaussian direction. The relaxed infimum formula is proved, not claimed as the conjecture.

## 1. Statement

Let M be a smooth compact connected weighted Riemannian probability manifold of positive dimension, with smooth positive density, with either no boundary or smooth convex boundary (use relative perimeter and Neumann spectral gap). Let λ>0 be the first nonzero eigenvalue of its weighted Laplacian (the optimal Poincaré gap). Isoperimetric profile I_X(a) denotes the infimum of weighted perimeter over measurable sets of probability a in the weighted space X. All products have probability product measure and the Riemannian ℓ² product metric. Denote by G_λ the real line with ordinary Euclidean metric and Gaussian probability of variance 1/λ.

By using cylindrical sets, I_{M^n}(a) decreases with n, so define

$$
I_\infty(a)=\inf_{n\ge1} I_{M^n}(a).
$$

**Conjecture (finite Gaussian compactification):** for every 0<a<1, some finite integer k=k(M,a)≥0 satisfies

$$
\boxed{I_\infty(a)=I_{M^k\times G_\lambda}(a).}
$$

M^0 is the one-point probability space. This asserts finite attainment of the hybrid dimension for each volume, not a dimension-independent fixed k across all volumes, not that all minimizers are Gaussian, nor that an optimal set ever exists in an unaugmented finite product. The already-valid equality with an infimum over k is proved next. For each fixed k the hybrid minimization itself has a minimizer: a minimizing sequence is tight in weighted L¹ because the compact base and Gaussian tail give uniformly small measure outside compact exhaustions, and local BV compactness and lower semicontinuity yield a volume-preserving limit. The proposed structural increment is that one Gaussian factor accounts for the remaining indefinitely many diffuse coordinates *exactly*, after finitely many influential coordinates.

## 2. Unconditional hybrid-infimum representation

**Theorem.** Under the above hypotheses,

$$
I_\infty(a)=\inf_{k\ge0} I_{M^k\times G_\lambda}(a).
$$

The nontrivial direction is I_∞≤I_{M^k×G_λ} for each fixed k. Here are details of the approximation.

Let f be a real first Neumann eigenfunction of M, mean zero and variance one, so ∫|∇f|²=λ. Compactness and smoothness give bounded f and gradient. For independent y_i from M put

$$
S_n(y)=n^{-1/2}\sum_{i=1}^n f(y_i),\qquad
G_n(y)=n^{-1}\sum_{i=1}^n|\nabla f(y_i)|^2.
$$

The central limit theorem gives S_n converging in distribution to standard normal, and the law of large numbers gives G_n→λ in probability. In particular the pair converges jointly in distribution and G_n remains uniformly bounded.

Work in the normalized Gaussian coordinate z=√λ t, where t is the physical coordinate of G_λ. For a bounded smooth h on M^k, the subgraph E_h={z≤h(x)} has volume ∫Φ(h(x))dμ^k and perimeter

$$
P_\lambda(h)=\int_{M^k}\phi(h(x))\sqrt{\lambda+|\nabla h(x)|^2}\,d\mu^k(x),
$$

where Φ and φ denote the standard Gaussian cdf and density. For b∈R let E_{n,b}={(x,y): S_n(y)≤h(x)+b}. The volumes converge to ∫Φ(h+b) and this convergence is uniform in b on compact intervals, since the distribution functions of S_n converge uniformly to the continuous Gaussian cdf.

For δ>0 the weighted coarea formula gives

$$
\int_{-\delta}^{\delta}P(E_{n,b})\,db
=\int \mathbf{1}_{\{|S_n-h(x)|<\delta\}}\sqrt{G_n+|\nabla h(x)|^2}\,d\mu^{k+n}.
$$

Boundary equalities in the indicator have zero probability in the limiting normal law. Joint weak convergence (x independent of y), boundedness of gradients and the formula above show convergence of this integral to

$$
\int_{-\delta}^{\delta}\int_{M^k}
\phi(h(x)+b)\sqrt{\lambda+|\nabla h(x)|^2}\,d\mu^k(x)db .
$$

There are levels b_n∈[−δ,δ] of finite perimeter with perimeter at most the average plus a term tending to zero. For δ small, the limiting average divided by 2δ tends to P_λ(h); their volumes differ from a_h=∫Φ(h) by at most O(δ)+o(1).

**Exact-volume correction.** Adjoin two independent M factors. In their interior, balls of sufficiently small radius have every sufficiently small prescribed positive volume t, with perimeter tending to zero as t→0 (dimension ≥2 and smooth positive density). If v=μ(E_{n,b_n})<a_h, take the union of its cylinder with the small independent cylinder of volume (a_h−v)/(1−v). If v>a_h intersect with the complement of a small independent cylinder of volume (v−a_h)/v. These operations correct volume exactly and add perimeter at most the small-cylinder perimeter, by the BV product rule. First take n→∞, then δ→0. It follows that I_∞(a_h)≤P_λ(h).

To pass from smooth bounded graphs to arbitrary finite-perimeter sets in M^k×G_λ, use Gaussian halfspace symmetrization in the fiber: at each x replace the slice by a lower half-line of equal Gaussian volume. This operation preserves volume and does not increase perimeter by the product symmetrization theorem (cf. [Morgan and collaborators, Steiner and Schwarz symmetrization in warped products](https://web.williams.edu/Mathematics/fmorgan/G09sub.pdf), and the Gaussian case using half-lines). In the usual BV formulation the graph perimeter for the slice volume v(x)∈[0,1] is the area functional

$$
\int\sqrt{\lambda I_G(v)^2+|\nabla v|^2}\,d\mu^k+|D^s v|_\mu ,
$$

with weighted singular variation, where I_G(v)=φ(Φ^{-1}(v)). Standard area-strict BV approximation on the compact smooth base permits approximation of this graph by smooth bounded-height subgraphs: first move v away from 0,1 by clamping or affine rescaling, then smooth in charts. The integrand is continuous, convex in its gradient and of linear growth with recession norm |ξ|; area-strict approximation preserves its integral. Volumes converge; the preceding independent-cylinder construction corrects their small discrepancies without increasing the limit. This supplies I_∞(a)≤I_{M^k×G_λ}(a) after taking the infimum over sets. For k=0 use constant h and the same argument.

Conversely the Gaussian factor may be ignored, so I_{M^k×G_λ}(a)≤I_{M^k}(a) for k≥1. Take the infimum. Together the two inequalities prove the displayed theorem. This is an approximation theorem, not finite hybrid attainment. (The volume correction and BV approximation here use the standard regularity/symmetrization facts cited above.)

## 3. The pure Gaussian claim is false

For the uniform circle of circumference one, λ=(2π)² by Fourier analysis. A half-circle has probability 1/2 and perimeter 2 (two endpoints). Its cylinder gives I_∞(1/2)≤2. The Gaussian line of variance 1/λ has

$$
I_{G_\lambda}(1/2)=\sqrt\lambda\phi(0)=\sqrt{2\pi}>2.
$$

Thus k=0 does not suffice in general. This example even has sharp logarithmic Sobolev constant equal to its spectral gap in the convention Ent(g²)≤(2/K_LS)∫|∇g|² (cf. [sharp interval/circle log-Sobolev inequality](https://msp.org/involve/2014/7-2/involve-v7-n2-p05-p.pdf)). One cannot simply replace λ by K_LS in a claim that the whole optimal profile is Gaussian at every mass.

## 4. Fixed hybrid dimensions have a sharp small-volume constant

**Theorem.** For any fixed compact connected base X=M^k (k≥0),

$$
\lim_{a\downarrow0}\frac{I_{X\times G_\lambda}(a)}{a\sqrt{2\log(1/a)}}=\sqrt\lambda .
$$

The upper bound is the pure Gaussian half-line cylinder. For the lower bound, choose a near-minimizer E of volume a and perimeter P_E=O(a√log(1/a)) by comparison with that cylinder. Let v(x) be its Gaussian slice volume. BV slicing gives ∫_X|Dv|≤P_E and, by one-dimensional Gaussian isoperimetry in each slice, P_E≥√λ∫_X I_G(v)dμ_X. The standard BV Sobolev inequality on the fixed compact positive-density base gives ||v||_p≤C_X(a+P_E) for some p>1 (e.g. p=d/(d−1) when d=dim X≥2; any fixed finite p in dimension one). If k=0 this is the ordinary Gaussian formula.

For any fixed 0<δ<1,

$$
\int_{\{v>a^{1-\delta}\}} v\,d\mu_X
\le a^{-(1-\delta)(p-1)}\|v\|_p^p
=O(a^{1+\delta(p-1)}(\log(1/a))^{p/2})=o(a).
$$

On the complement, the Gaussian tail asymptotic gives, uniformly for positive v≤a^{1−δ},

$$
I_G(v)\ge(1-o(1))v\sqrt{2(1-\delta)\log(1/a)}.
$$

Integrate the lower estimate over the complement, whose total slice mass is a−o(a). Divide by a√(2 log(1/a)), let a tend to zero and then let δ tend to zero. This proves the theorem.

In contrast, [Lei Yu, September 2026, Theorems 1.2 and 1.5](https://arxiv.org/abs/2609.23537) reports the **infinite-product** small-volume asymptotic constant √K_LS under CD(0,∞) hypotheses, including log-concave densities on convex Euclidean subsets by its approximation theorem. We invoke that theorem as an external preprint, not a new result of this project. Whenever K_LS<λ and the theorem applies, the preceding fixed-k theorem implies that no fixed finite k can give the conjectural exact hybrid representation for every sufficiently small volume. More strongly, any choice k(a) of attaining hybrid dimensions must tend to infinity as a↓0: otherwise a sequence with bounded k would contradict the two different constants.

## 5. An explicit family forcing unbounded hybrid dimension

Consider the interval [0,1] with ordinary metric and probability density e^{b x}/Z_b, small b≠0, Neumann boundary, where Z_b normalizes the density. Its affine potential gives log-concavity and CD(0,∞) in the convex-subset setting. The first nonconstant Neumann eigenfunction of the operator f''+b f' is

$$
f_b(x)=e^{-bx/2}\left(\cos(\pi x)+\frac b{2\pi}\sin(\pi x)\right),
\qquad \lambda_b=\pi^2+b^2/4.
$$

The eigenfunction equation and endpoint Neumann conditions follow directly by differentiation; the Sturm–Liouville spectrum follows from conjugation by e^{−bx/2}: the nonzero eigenvalues are π²j²+b²/4, j≥1. Integration of the equation gives μ_b-mean zero. The cubic moment is zero at b=0 and its derivative there is

$$
\frac{d}{db}\mathbb E_{\mu_b}[f_b^3]\bigg|_{b=0}
=\int_0^1\left(-\frac x2\cos^3\pi x+\frac{3}{2\pi}\cos^2\pi x\sin\pi x\right)dx
=\frac{16}{9\pi^2}>0.
$$

Thus this moment is nonzero for sufficiently small nonzero b. For g=1+t f_b, the entropy expansion about t=0 is

$$
\operatorname{Ent}_{\mu_b}(g^2)=2t^2\mathbb E f_b^2+\tfrac23 t^3\mathbb E f_b^3+O(t^4),
\qquad
2\mathbb E|g'|^2=2t^2\lambda_b\mathbb E f_b^2.
$$

Choose the sign of sufficiently small t to make the cubic term positive. By the variational definition of optimal K_LS, this proves K_LS<λ_b. Under Yu's cited infinite-product theorem, the conjectural least finite hybrid dimension for this concrete base must diverge as a↓0. So a stronger “fixed finite number of influential factors at all volumes” assertion is false even in a smooth log-concave interval. It is not a refutation of finite attainment separately at each fixed volume.

## 6. Prior art, red team and next century

Classical Gaussian symmetrization, CLT upper bounds, tensorization and Bobkov-type inequalities were not invented here. [Barthe–Cattiaux–Roberto on product profiles](https://perso.pages.math.cnrs.fr/users/cyril.roberto/Articles/Barthe-Cattiaux-Roberto-EJP-07.pdf) and [Milman on slab isoperimetry](https://arxiv.org/abs/2403.06602) (including explicit symmetry-breaking Gaussian slab examples) provide the natural context. [Yu's precise small-volume identity](https://arxiv.org/abs/2609.23537) is distinct from the new finite hybrid attainment claim. No exact matching theorem for the latter was found in our focused search.

A counterexample could be a fixed M and fixed a>0 for which the hybrid profiles decrease strictly forever, or approach their infimum without ever attaining it. The proof of the hybrid infimum formula cannot rule out infinitely many persistent influenced directions. If the conjecture is true, subsequent mathematics needs quantitative control of the minimal k(M,a), stability of the classification under metric perturbation, topology of hybrid minimizers, and phase transitions as a varies. If false, the counterexample opens a classification of genuinely infinite-factor extremal geometry. This is a structural question about asymptotic dimension, not a promise that AI will need a long time to compute finite-dimensional examples. Current scope warrants S* research screening, not independently certified SSS.
