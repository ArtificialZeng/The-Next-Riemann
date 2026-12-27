# SU(N) Haar commutator sources: a uniform holomorphic disk and real-source limits

Let U,V be independent Haar SU(N), C=[U,V]. The PPCC scaling for a real fundamental commutator mark is Z_N(z)=E exp(N z Re Tr C). The holomorphic trace line instead uses H_N(z)=E exp(N z Tr C). These are different source problems (the latter ties the real and imaginary sources as z and i z). The following proves a uniform disk for the second, not for the first.

## 1. Uniform all-rank holomorphic disk

For every irreducible character χ_λ, two Schur averages give E χ_λ(C)=1/d_λ. Indeed condition on V, average U in the representation to obtain χ_λ(V)/d_λ times identity, and integrate |χ_λ(V)|² by orthogonality. Expand (Tr C)^m via Schur–Weyl duality: for partitions λ of m with at most N rows, multiplicity f^λ=m!/∏ h_{ij} (hook lengths), while dimension d_λ=∏(N+j−i)/h_{ij}. This decomposition remains valid after restriction to SU(N), including coincidences due to determinant twists: apply the character expectation to each summand, with its multiplicity. Therefore exactly

    H_N(z)=Σ_{m≥0} z^m Σ_{λ⊢m,ℓ(λ)≤N} Π_{(i,j)∈λ} N/(N+j−i).

For each column of height h≤N, the content factors have product at least N(N−1)…(N−h+1)≥(N!)^{h/N}≥(N/e)^h. The first inequality follows from comparing the geometric mean of the largest h factors with the mean of all N; the second from log N!≥∫_1^N log t dt. Thus every summand is ≤e^m in modulus before multiplication by |z|^m. The partition number p(m) is at most 2^{m−1} for m≥1 by comparison with ordered compositions, so on |z|≤1/(4e),

    |H_N(z)−1|≤Σ_{m≥1}2^{m−1}(e|z|)^m≤1/2.

This is an unconditional uniform zero-free disk for the actual SU(N) commutator holomorphic line, including all determinant identifications. It needs no asymptotic or saddle-point approximation. For every fixed m, the content factors converge to one as N→∞ and every partition is eventually allowed. The same bound yields locally uniform convergence on |z|<1/(2e) to Σ_{m≥0}p(m)z^m=∏_{j≥1}(1−z^j)^(−1) (the convergence and generating identity also follow directly by expanding the product). This leading limit differs from the one-sided single Haar holonomy source of Round XXXVIII.

## 2. A rigorous shrinking disk for the real source, not a uniform disk

One can improve the elementary bounded-mark half-plane estimate (radius proportional to N^-2) using compact-group concentration. Give SU(N) the bi-invariant metric with norm ||X||_HS on its Lie algebra. Its Ricci tensor is N/2 times this metric: the bi-invariant formula is −1/4 of the Killing form, whose SU(N) value is 2N Tr(XY). The product metric on SU(N)^2 has the same Ricci lower bound. For Y=ReTr[U,V], differentiating either U or V contributes two terms each bounded by √N times the Hilbert–Schmidt norm of the tangent, by unitary invariance and trace Cauchy–Schwarz. Thus Y is 2√(2N)-Lipschitz. By the classical Bakry–Émery log-Sobolev/Herbst bound for normalized volume with Ricci≥κ>0, the centered variable Y₀=Y−EY satisfies E exp(tY₀)≤exp(L²t²/(2κ))≤exp(8t²), t real. In particular E Y₀²≤16 and E exp(s|Y₀|)≤2 exp(8s²) for s≥0.

For complex w, |exp(wY₀)−1|≤|w||Y₀|exp(|w||Y₀|). Cauchy–Schwarz gives

    |E exp(wY₀)−1| ≤ 4|w| sqrt(2 exp(32|w|²)).

At |w|≤1/100 this is less than one. Since Z_N(z)=exp(Nz EY) E exp(Nz Y₀), the source is zero-free on |z|≤1/(100N). This is only a shrinking disk. Concentration alone controls ordinary trace deviations, while the planar source N z Y has size N even for fixed z; the bound cannot be extrapolated to a fixed-radius disk. Classical background: Bakry, Gentil and Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Springer (2014), curvature criterion and Herbst argument.

The exact mixed real-source expansion is a sum over tensor powers of both fundamental and dual representations, or equivalently character coefficients c_λ(Nz)/d_λ of exp(Nz ReTr). Unlike the holomorphic case, fundamental–dual contractions generate large scalar terms on the N² scale. A direct coefficientwise absolute estimate around the constant one cannot yield a useful fixed-radius Rouché bound: already the z² coefficient is of order N². One would need to remove a nonvanishing leading exponential (and control all contraction and determinant sectors relatively, not absolutely). The U(N) single-holonomy Fredholm identity in Round XXXVIII does not establish such an estimate for this genus-one character-weighted sum. No all-N real/two-source commutator disk is proved here.

## 3. Exact SU(3) and SU(4) real-source zero certificates

The companion `commutator_checks.py` is standard-library-only and implements exact Pieri character multiplication and Weyl dimensions. At each step the summed multiplicity times dimension equals (2N)^m. Dividing the character-weighted sum by (2N)^m gives the exact moments μ_m of W=ReTr C/N. The source Taylor coefficient is N^(2m) μ_m/m!.

For a rational complex center z₀ and radius ε, shift the degree-L Taylor polynomial exactly, obtaining coefficients a_j in powers of z−z₀. On the disk, the omitted exponential tail is at most

    T^(L+1)/(L+1)! / (1−T/(L+2)),   T=N²(|Re z₀|+|Im z₀|+ε),

since |W|≤1, provided T<L+2. Lower-bound |a₁| by max of absolute real and imaginary parts, and upper-bound all other coefficient magnitudes by the corresponding ℓ¹ norms. If ε|a₁| exceeds the constant, nonlinear polynomial terms and omitted tail, Rouché gives exactly one zero in that disk, counted with multiplicity.

| Rank | center (rational decimal) | radius | Taylor L | linear lower | rest upper |
|---:|---|---:|---:|---:|---:|
|3|0.200332+0.753482i|0.001|55|0.0011721106158895|0.00000659380613558|
|4|0.385260+0.665108i|0.001|65|0.0017821454382823|0.0000184781888671|

The inequalities are checked with exact rational arithmetic; displayed decimal values are only summaries. There are 120 exact dimension identities and two rational Rouché certificates. Rank 2 is independently certified in Round XXXVIII at center −0.177654+0.851344i with the same radius. These are isolated disks containing actual complex zeros, not certificates that these are globally nearest zeros, and not asymptotic evidence resolving the all-rank disk. The computation can be reproduced by `python commutator_checks.py`.

## 4. The precise relative-normalization obstacle

Expand the smooth central function F_z(U)=exp(Nz ReTr U) in irreducible SU(N) characters. The coefficient c_0(z) is its Haar integral; real-trace.md now shows it is nonzero for |z|<=1/32 and gives uniform exponential relative comparison to exp(N² z²/4). The smooth character series is absolutely summable after any fixed number of Laplace integrations by parts at fixed N and compact z sets: use Casimir quadratic growth and polynomial growth in weights of dimensions at fixed N. Thus termwise Schur averaging is legitimate and
 
    Z_comm(N,z)/c_0(z)=1+sum_(lambda!=0) c_lambda(z)/(d_lambda c_0(z)).

A sufficient fixed-radius theorem would bound the absolute value of this nontrivial sum by a uniform constant <1 (or prove its normalized holomorphic zero-free limit plus local uniform convergence). This is a relative estimate, not the holomorphic line's simple content denominator estimate.

There is an exact reason that the natural Cauchy–Schwarz approach fails at fixed nonzero z. Parseval gives sum |c_lambda(z)|²=||F_z||²_2=c_0(2 Re z). For |z|<1/64 the real-trace theorem applies also to 2 Re z. Writing z=x+iy,

    ||F_z||_2/|c_0(z)|
       = exp(N²(x²+y²)/4)(1+O(exp(-cN))),

with a positive c on any fixed smaller closed disk. This follows by the relative determinant estimates, since the numerator has leading factor exp(N² x²/2) and the denominator modulus exp(N²(x²-y²)/4). Even removing the trivial coefficient cannot cure this exponential growth, because its squared fraction of the full L² norm tends to zero at each fixed z≠0. Meanwhile the dimension-weight factor (sum_(lambda!=0) d_lambda^-2)^(1/2), whenever finite, is at least 1/N from the fundamental representation alone. The absolute Cauchy–Schwarz upper bound thus grows at least as exp(N²|z|²/4)/N. Bounding the Witten zeta/dimension sum alone, even at its best possible polynomial scale, cannot supply a fixed-radius normalized sum estimate by this method. This is a barrier for the inequality, not a lower bound on the actual character-weighted sum. Dual contraction sectors and relative complex cancellation are the remaining analytic problem.

Classical arbitrary unitary multi-matrix small-potential asymptotics are relevant antecedents: [Collins–Guionnet–Maurel-Segala, arXiv:math/0608193](https://arxiv.org/abs/math/0608193) explicitly separates formal/real-parameter comparison from uniform complex convergence in its introduction. Neither fixed-order topological asymptotics nor real-axis positivity by themselves imply a finite-N zero-free disk; Round XXXVIII gave a smooth positive compact-gauge countermodel to that inference. No shrinking-zero sequence for this actual un-tilted SU(N) commutator source has been established.
