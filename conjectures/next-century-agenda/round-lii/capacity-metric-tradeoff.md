# Typed ancillary spectrum, Gram distortion and exact marked Vandermonde identity

A spectral lift and an isometric marked lattice embedding are different optimization problems. The following statements make valid quantitative bounds precise, and give countermodels to stronger untyped tradeoffs. No universal Euclidean spectral realization assumed.

## 1. Two ancillary quantities and primitive embedding codimension

Let commuting G-self-adjoint integral target (L,G;M_j) have a single field orbit K of degree m (one copy initially). A Euclidean lift consists of commuting symmetric integer S_j on Z^N and integral injective B:Z^m→Z^N with S_jB=BM_j and BᵀB=G. Marked embedding is stronger than asking that empirical spectrum agree. If target orbit appears with multiplicity t≥1, **spectral ancillary mass** α_spec=1−tm/N counts nonconjugate joint outliers only. **Carrier codimension fraction** α_car=1−m/N counts complement of the specified one-copy image, including other copies of the target. These can differ radically. Primitivity means BZ^m saturated in Z^N, not automatic.

**Theorem 1.** For a primitive embedding, each prime p,
$$
\dim_{\mathbb F_p}\ker(G\bmod p)\le N-m .
$$
Indeed B mod p injective by saturated Smith form; W=im B mod p in standard nondegenerate F_p^N. The restricted bilinear form has radical W∩W^⊥, of dimension nullity G, ≤dim W^⊥=N−m (valid also p=2). The bound is sharp: take B=(aI_m;bI_m) with coprime a,b, det metric G=(a²+b²)^m, primitive by Bézout. If a²+b²>1, a prime divisor forces N≥2m; this construction attains it, independent of operators when M_j already symmetric Euclidean (take S_j=M_j⊕M_j). Condition number in fixed orthonormal source coordinates one, yet α_car≥1/2. **α_spec=0** here: all ambient spectrum lies in the target orbit, no ancillary outlier needed. Hence no implication from this constraint to positive α_spec. Without primitivity, B=aI gives arbitrary scalar Gram volume with N=m.

For a primitive entire target-isotypic image filling ambient space, G is unimodular in any integral basis if α_spec=0. A selected one-copy mark need not fill ambient, and a nonprimitive monomial lattice need not be saturated. These are essential quantifier distinctions.

## 2. Exact marked Gram–Vandermonde–entropy identity

Suppose joint target orbit O={σa} size m and multiplicity one in chosen rational carrier (it may have higher multiplicity in ambient lift). Choose nonzero integral cyclic vector v in that one-copy carrier, m linearly independent integral monomials p_i(a); mark lattice basis columns B_i=p_i(S)v (not necessarily primitive). Let q_σ=||P_σv||²>0, Q=||v||²=Σq_σ, w_σ=q_σ/Q, V=(p_i(σa))_{i,σ}. Orthogonal joint projections give
$$
G=V\operatorname{diag}(q_\sigma)V^T,\qquad
\det G=Q^m\det H_U\,e^{-m D(U\Vert w)},
\quad H_U=m^{-1}VV^T,
$$
where U uniform, D(U||w)=−m^{-1}Σlog(mw_σ)≥0 by Jensen. Proof determinant multiplication. Thus a precise capacity/Gram law requires cyclic norm and spectral weights; these marks cannot be inferred from unweighted law.

For full target-isotypic multiplicity t take t integral K-linearly independent generators v_a spanning it over K, mark B columns p_i(S)v_a. For each embedding let Q_σ=(⟨P_σv_a,P_σv_b⟩) SPD t×t (basis after field embedding), Q_tot=ΣQ_σ. Orthogonality yields
$$
G=(V\otimes I_t)\operatorname{diag}_\sigma(Q_\sigma)(V^T\otimes I_t),
\qquad \det G=(\det V)^{2t}\prod_\sigma\det Q_\sigma.
$$
Strict concavity logdet gives avg logdet Q_σ≤logdet(Q_tot/m), equality iff all matrices equal (Hessian directional −tr(Q^{-1}H Q^{-1}H)). Let D_P(C)=sup_{x_j∈C}|det(p_i(x_j))| for compact support C containing orbit. With α_spec=1−tm/N,
$$
\frac{\log\det G}{N}-\frac{1-\alpha_{spec}}t\log\det(Q_{tot}/m)
\le\frac{2(1-\alpha_{spec})}{m}\log D_P(C).
$$
Sharp determinant/concavity steps; equality iff weights equal and orbit maximizes determinant. For total-degree ≤h monomials with m=binom(h+d,d), l_h=dhm/(d+1), RHS=2(1−α_spec)dh/(d+1) log δ_h(C). This is exactly the transfinite diameter normalization of Round L. At critical δ(C)=1, divided by h RHS tends to zero (with degree-dependent marks explicitly retained). Not an unconditional bound on Gram volume without Q_tot. In particular each mark can be rescaled. Single-copy inequality also gives Q≥m (det G)^{1/m}/D_P(C)^{2/m}, and det G≥1 for integral Gram. Independently det V² is a nonzero integer by integral discriminant of linearly independent algebraic integers, so the capacity exclusion δ<1 is already of JASR type.

## 3. Exact multivariate critical-cube Euclidean benchmark

For odd prime p, h=(p−1)/2, let T_p be h×h path adjacency with last diagonal −1. For h=1 it is [-1]. It is obtained by restricting p-cycle adjacency to antisymmetric basis e_j−e_{−j}, where f_0=0,f_{h+1}=−f_h; normalized sine Fourier eigenvectors give simple eigenvalues 2cos(2πk/p), k=1,…,h, exactly the conjugates of real cyclotomic trace. Distinct primes give disjoint cyclotomic fields, so tensor-factor T_{p_i} commute on standard Z^{∏h_i} and realize the joint orbit product with multiplicity one. As primes→∞ law tends to product arcsine, the XI/Round L admissible critical cube, δ=1.

Use v=e_1 on each path and p_i monomials powers 0,…,h−1. Krylov columns e_1,T_pe_1,…,T_p^{h−1}e_1 triangular with leading unit along path, determinant±1. Thus Gram determinant1, Q=1. Normalized sine vectors give q_k=(4/p)sin²(2πk/p), ∏q_k=p^{1−h}, since ∏_{j=1}^{p−1}|1−ζ^j|=p and residues paired so ∏_{k=1}^h sin²(2πk/p)=p/4^h. Consequently det V²=p^{h−1}; exact D(U||w)=(h−1)/h log p−log h→log2. For d tensor factors, rectangular monomials, V=⊗V_i, product weights, det V²=∏p_i^{m(1−1/h_i)} (m=∏h_i), KL=sum→d log2, Gram det1 exactly. Thus the nontrivial marked entropy cancels Vandermonde growth in the genuine critical joint orbit, no ancillary.

## 4. No universal ancillary-to-volume function, even at critical capacity

In the above critical family use primitive B=(aI;bI) with gcd=1 and duplicate ambient matrices. As |a|→∞ (b=1), α_spec=0, α_car=1/2, κ(G)=1 in marked basis, but (log det G)/N=(1/2)log(a²+b²)→∞, while Theorem 1 certifies minimal primitive codimension. Same joint measure, same lattice Hermite ratio under scalar rescale, arbitrarily different volume. Append arbitrary zero spectator joint sites (outside the cyclotomic orbit; odd prime cosines nonzero) to make any rational approximant of α_spec while retaining Gram. Conversely B=I and arbitrarily many zero spectators yields Gram I with arbitrary α_spec. Nonminimal lifts do not give lower bound on ancillary need. If measuring a specified basis shape, even normalizing average scale does not bound its condition number: T_5 eigenvalues φ^{-1},−φ, φ=(1+√5)/2; B_k=(I;T_5^k) primitive, G=I+T_5^{2k} eigenvalues 1+φ^{-2k},1+φ^{2k}, so coordinate κ→∞ and det/(tr/2)^2→0, pure spectral target. This is **basis-marked** shape distortion, not an intrinsic lattice Hermite invariant. Arbitrary Gram eigenvalues change under integral basis congruence (see [gluing](isotypic-gluing.md)).

For genuine spectral outliers with norm constraint, [bounded spectral obstruction](bounded-spectral-obstruction.md) gives separately α≥δ/(R+δ), δ=2−1/h−mean(P(a))>0 and R bound P(outliers) for PSD polynomial image. Its threshold is sharp already in irreducible degree h via 2I+T_p (p=2h+1 prime), connected PD integer symmetric, trace 2h−1. This bound and the weighted Vandermonde bound are different restrictions, not a universal single scalar tradeoff.

## 5. A scalar rank-correction method does not preserve simultaneous commutation automatically

For commuting rational symmetric A_i and a common rank-one correction S_i=A_i−c_i zzᵀ, compute [S_i,S_j]=[c_iA_j−c_jA_i,zzᵀ]. By symmetry, vanishing iff z eigenvector for each c_iA_j−c_jA_i (zero z trivial). In joint eigenbasis, c_i x_j−c_j x_i constant on every joint point where projection of z nonzero. For nonzero vector c this means all those points lie on one affine line parallel c. Thus if at least three noncollinear marked joint points have nonzero z projections, no nontrivial common-direction rank-one correction family preserves commutation. This precisely delimits direct transfer of [Davis scalar rank-one correction, Dec27](https://itsdavis.com/solved-conjectures/results/bukh-graph-multiplicity/proof/). It is not a refutation of more general higher-rank corrections, separate directions or the monogenic case where other operators are integral polynomials in a single corrected matrix. The corrected operator spectrum can have exceptional eigenvalues/large norm, so not a bounded-carrier realization theorem. No claim this result disproves the recent scalar paper.

## 6. Scale-free metric attachment is automatic from a spectral lift

Suppose target field K=Q(a), stable full lattice Λ, desired positive rational invariant pairing G. As in [gluing §1](isotypic-gluing.md) it equals Tr(bxy) for totally positive b. In any existing Euclidean spectral lift choose rational K-copy W of the target (may be among other copies and outliers), rational intertwiner j:K→W, so Euclidean restricted pairing Tr(cxy) for totally positive c. Ratio d=b/c totally positive. Express d as sum of at most 4m field squares, m=[K:Q], by this elementary argument: embedded K dense as rational vector space in R^m; choose x_i∈K close to standard axes, so squared embedding column matrix close to identity, invertible. Solve d=Σr_i x_i² with r_i>0 by continuity; they are rational since the x_i² are Q-basis of K. Each positive rational r_i is sum of four rational squares by four-square theorem after clearing denominator. Thus d=Σq_j² in K. Stack j(q_j x) into at most4m copies of ambient lift; clear denominators by common integer D so Λ maps integrally. Pullback Euclidean form is D²G, exact intertwining all operators. Duplicating ambient lift preserves **α_spec and operator norms**, but not carrier codimension, and D uncontrolled, embedding may be nonprimitive. Consequently mere attachment up to unrestricted square scaling/multiplicity is no independent conjecture once unmarked spectral lift exists: require genuine primitive/scale-controlled condition, not a wrapper.

Finally scalar eigenvalue inclusion gives tensor product simultaneous lift: each individual α_i has a symmetric integral matrix containing it (Estes/Salez), tensor separate factors. If d_i individual degrees, t_i individual target multiplicities, N_i ambient sizes, m joint degree, exact target joint mass is m∏t_i/∏N_i; scalar near-purity alone yields limit m/∏d_i, not1 unless field degrees multiply. Repeated coordinate (a,a) gives 1/m by tensor strategy, not a refutation of alternative trivial diagonal pairing. If joint order is monogenic by θ with all marks integral polynomial functions of θ, a scalar near-pure θ lift postprocessed by those polynomials already gives commuting near-pure lift, with possible norm blow-up and outlier collisions. Thus nonmonogenic/correlated order data and norm/metric control, not merely multiple symbols, are the genuine remaining issues.
