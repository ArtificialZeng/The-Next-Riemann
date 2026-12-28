# Atomless bounded Euclidean spectral obstruction and exact ancillary lower bound

This result survives arbitrary multiplicity stabilization, not just fixed rank. It refutes a tempting **strengthening** of JASR using uniformly bounded Euclidean integer symmetric models, not the original arbitrary integral positive metric JASR. Classical trace bounds and Serre–Smith equilibrium method credited below.

## 1. Elementary connected integer trace inequality

For an integral symmetric positive semidefinite real matrix A of order n, rank r and c connected components of its off-diagonal nonzero graph (isolated vertices included),
$$
\operatorname{tr} A\ge n+r-c .
$$
In particular positive definite gives tr A≥2n−c, and connected tr A≥2n−1. This is the classical McKee–Yatsyna bound in the definite connected case ([LAA 2014](https://doi.org/10.1016/j.laa.2013.11.032)); give a direct proof here including rank version.

It suffices to prove connected, by induction. n=1 immediate. Diagonal zero implies entire row zero by PSD minors, impossible if connected n>1. If all diagonals ≥2, trace≥2n. Otherwise permute a diagonal 1 first, write A=[[1,bᵀ],[b,C]]. Schur complement S=C−bbᵀ integral PSD of rank r−1 (congruence). Every component of graph S meets the support of b: if none of its vertices has b_i≠0, all off-block entries of C equal those of S, and there is no edge to removed vertex either, contradicting connectedness of A. Hence number c′≤#supp b≤||b||². Apply induction componentwise:
tr A=1+tr S+||b||²≥1+(n−1)+(r−1)−c′+||b||²≥n+r−1.
Equality already for path tridiagonal PD with first diagonal 1, others 2, neighboring offdiag 1 (principal minors all 1), so constant term sharp.

## 2. Bounded atomless limit barrier

**Theorem 1.** Let A_N integral symmetric with uniformly bounded operator norm, empirical spectral measures μ_N→μ atomless supported in [0,∞). Then liminf tr A_N/N≥2, even allowing o(N) negative/zero eigenvalues provided μ has no atom at zero. In particular for uniformly norm-bounded symmetric integer B_N with atomless empirical limit ν and ν({0})=0,
$$
\int x^2\,d\nu(x)\ge2 .
$$

First PSD case: for every fixed K, there are only finitely many connected matrix blocks of size≤K, since entries integral bounded by norm R. Their eigenvalues belong to fixed finite set, whose μ_N mass→0 by Portmanteau and atomless μ. Hence fraction vertices in such blocks→0; number components/N≤1/K+o(1). Rank/N→1 because zero mass→0. Apply §1 then K→∞. Apply to positive semidefinite B_N² (or note ν square-pushforward atomless), and weak compact convergence transfers second moment.

For general A_N, uniform row squared norm ≤R² bounds graph degree by Δ=floor R² (if all blocks isolated, cannot have atomless limit). Same finite-block argument. Partition large connected components into connected chunks of sizes between K and (Δ+1)K: take rooted spanning tree; repeatedly remove deepest subtree of size≥K with child subtrees<K (size≤1+Δ(K−1)); if final leftover size<K, merge it into an adjacent prior chunk. Chunks connected in original graph. Call a chunk bad if its induced principal matrix has a nonpositive eigenvalue. Quotient adjacency graph has degree≤Δ(Δ+1)K. Greedy independent set among bad chunks yields at least #bad/[1+Δ(Δ+1)K] with no edges between. Extend their nonpositive Rayleigh vectors by zero; span has nonpositive form since supports disjoint/no cross terms. By min–max #bad≤C(K,Δ)·#{eigenvalues≤0}=o(N) (closed nonpositive set has zero μ mass). Bad and small vertices o(N), trace contribution ≥−R o(N). Good chunks positive definite and connected have trace≥2size−1, at most N/K chunks. Thus liminf≥2−1/K, K→∞. This extends the connected trace bound to weakly convergent bounded integer sequences, not merely exact positive irreducible characteristic polynomial powers.

## 3. A rational exact admissible countermodel, realized by actual generic orbits

Let a=9/100,b=441/100,c=1/5. Arcsine ω on [a,b] with density 1/(π√((b−x)(x−a))); let η(dx)=√(ab)/x·ω(dx) (probability), μ=(1−c)ω+cη. This is Serre's construction, cf. [Smith Annals 2024, Example5.16 and Prop5.15](https://arxiv.org/pdf/2111.12660), with deliberately simple rational parameters rather than optimized trace value.

Put B=(b−a)/4=27/25, A=(√a+√b)²/4=36/25. Arc substitution x=(a+b)/2+(b−a)/2 cosθ and Jensen on the unit circle give ∫log|z−x|dω≥log B (equality on interval) and ∫log x dω=log A by solving the quadratic factor at z=0. Under t=1/x, η pushes to arcsine on [1/b,1/a] (direct Jacobian), with B′=B/(ab), A′=A/(ab). Thus η has log x integral −log A′ and, with U_η=−∫log|z−x|,
U_η(z)+log|z|≤−log B′+log A′=log(A/B) for z≠0, by factor z−1/t=z(1/z−t)/t in modulus. Therefore
$$
U_\mu(z)+c\log|z|\le -\log B+c\log A<0,
\qquad \int\log x d\mu=(1-2c)\log A+c\log(ab)>0 .
$$
Both strict inequalities exact: A<B⁵ since 36·25⁴<27⁵, and A³ab>1 (rational). For integer polynomial P with P(0)≠0, factor over C, potential inequality shows ∫log|P|≥(1−c)log|leading coefficient|+c log|P(0)|≥0. Factor out any power of x using positive log integral. Mean exactly
$$
\int x\,d\mu=c\sqrt{ab}+(1-c)(a+b)/2=963/500<2.
$$
No numerical approximation of logs needed. The Hölder atomless law μ satisfies Smith admissibility.

Let ν symmetrized pushforward under ±√x, supported in [−21/10,−3/10]∪[3/10,21/10]. For any nonzero integer P, P(√x)P(−√x) is nonzero integer polynomial of x, so log integral against ν is half log integral against μ, nonnegative. ν itself Hölder and compact, second moment 963/500<2. The interval [−21/10,21/10] has capacity 21/20>1. By established Smith Thm1.5, ν is a limit of generic totally real integral single-orbit laws with all conjugates inside this interval. For multivariate realization, use the **prescribed large degree Hölder case** of Smith's proof §4.1 (Eisenstein polynomials of degree n for every sufficiently large n), with same interval; equivalently consult [Orloski–Sardari 2302.02872v2](https://arxiv.org/html/2302.02872v2) Thm1.5 and their real-root construction. Choose d different prime degrees tending to infinity, so fields jointly linearly disjoint in the degree sense (induct, degree of compositum divisible by coprime individual degrees and ≤product, hence equals product); all Cartesian embeddings occur. The joint limit ν^⊗d is full-dimensional, so polynomial genericity follows by closed zero-set/absolute continuity. It belongs to R(K) and A(K) with K=[−21/10,21/10]^d by XI norm induction. More directly, tensor positivity follows via iterated resultants as in XI. But no sequence of commuting Euclidean integer symmetric models with uniformly bounded operator norms can have this joint limit: first marginal alone violates Theorem 1. This holds for every d≥1 and **regardless of growing multiplicities or bounded-norm ancillary mass tending to zero**. The arbitrary SPD integral trace-lattice realization remains valid by original JASR dictionary. The obstruction therefore cannot be repaired by simple stabilization.

## 4. Sharp finite support penalty for bounded ancillary spectrum

**Theorem 2.** Let S_j commute, Euclidean integer symmetric on Z^N; choose an integer polynomial P so A=P(S) is PSD (e.g. P is a square). Suppose A spectrum includes a totally positive irreducible orbit of degree h with common multiplicity, accounting for fraction 1−α of N counted with algebraic multiplicity. Let t be its average eigenvalue, and every other eigenvalue of A be ≤R. If δ=2−1/h−t>0, then
$$
\alpha\ge\frac{\delta}{R+\delta}.
$$
Equivalently (for α>0), R≥δ(1−α)/α. Proof: each connected A block containing any target conjugate must contain **all** h, since charpoly integral. Number such blocks ≤(1−α)N/h, their summed dimensions and summed ranks each ≥(1−α)N (target nonzero). By §1 trace≥(2−1/h)(1−α)N; other blocks PSD. Upper trace≤t(1−α)N+RαN. Rearrangement. In particular if α=0 and δ>0, not even any characteristic-polynomial power is possible. This lower bound is for the outliers of the polynomial spectral *image*, so if a joint target has nonconjugate spectators mapping to same orbit, its true joint ancillary fraction can be larger; the lower bound still applies to it. With S first coordinate and P=x², R may be ||S||². The δ gap is strict for sufficiently large degrees in the above bounded orbit construction. No unconditional bound of this form without the norm constraint (outliers may escape).

This is an exact trace-derived constraint; not a claim the bound always attained. The coefficient 2 is sharp for atomless bounded Euclidean limit, path adjacency has arcsine law on [−2,2] with second moment 2. Its square has trace 2N−2, rank asymptotically N and mean→2. This also explains why the obstruction does not touch XI's critical cube product calibration. [Davis Dec27 fixed-algebraic near-pure claims](https://itsdavis.com/solved-conjectures/results/bukh-graph-multiplicity/proof/) permit large entries and do not contradict bounded-spectrum restriction. No global priority beyond the reviewed sources certified.

**Moment-integrability wall.** The same proof of Theorem 2 gives, without a uniform outlier bound, normalized aggregate outsider P-eigenvalue contribution at least δ(1−α). In particular when P=x₁² and α_spec→0 along bounded genuine target laws with limiting second moment 963/500 and h→∞, outsider second moments have liminf≥37/500>0 (joint outsiders may include collisions under P, which can only increase their mass). Thus a near-pure weak spectral limit may be possible through escaping outliers, but uniform second-moment integrability and W₂ convergence are impossible. This conclusion can also be seen from §1 without bounding any individual outlier. The exact target field degree of a squared prime-degree generator is that prime when degree>2. The penalty therefore applies directly to the joint orbit sequence in §3.
