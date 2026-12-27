# Day-1 boundary theorems and anti-collapse tests

These are mathematical separations of observation categories. Only the indicated synthetic models address what follows formally from pointwise rank convergence; none claims logical independence of two open conjectures in ZFC.

## 1. Sharp rank-metric versus Hamiltonian norm boundary (actual group)

The permutation/rank-metric accuracy and **exact** tracial multiplicativity in ORSA cannot be replaced by arbitrary approximate unitaries, even with operator-norm multiplication errors tending to zero and the correct regular trace on every fixed word.

Take G=Z², a,b its generators; use M(0) from Calibration §3.2,

    M(0) = [1  0  b;  0  1  a;  a  −b  0].

In the group algebra the last Schur complement is ba−ab=0, so its regular rank is 2. For each N>1 let ω=exp(2πi/N), and on C^N use Ue_j=ω^j e_j and Ve_j=e_{j+1 mod N}. Then U V=ω V U. Define a model of a^i b^j by U^i V^j. For every fixed pair of group elements multiplication differs by a scalar phase ω^{O(1)}→1, even in operator norm. For every fixed nonidentity element the trace is eventually zero: if j≠0 the shift has no fixed points; if j=0 and i≠0 use the geometric sum. Thus the local word trace tests are asymptotically exactly regular.

However M(0) evaluated at U,V has last Schur complement VU−UV=(1−ω)VU, an invertible N×N matrix. Its normalized rank is **3**, not 2. The difference is exactly one, independent of N, while the operator-norm defect tends to zero. This demonstrates that almost multiplicativity in norm or Hilbert–Schmidt norm does not approximate the algebraic rank law. In Hamming permutation models the rank of the multiplication error is small by column support; here it is full. This obstruction is not a refutation of ORSA as stated.

It also illustrates why one must retain both row and column elimination/cancellation partners. A zero Schur complement is an exact algebraic interaction, not a feature detectable from the separate block spectra.

## 2. No all-support uniformity; no torsion-blind integer quantization

On G=Z, the cyclic quotients of size N have zero local defect eventually on every fixed finite ball. The moving scalar a_N=u^N−1 has regular rank 1 (nonzero Laurent polynomial) and finite quotient rank 0. Thus one cannot demand an error modulus independent of the fixed support. This obstruction holds over every field, including C.

On the group of order 2, the exact regular permutation model of 1−u has ordinary rank 1 in dimension 2 over every field: both columns are negatives of one another, one is nonzero, even in characteristic two. Its normalized rank is 1/2. Unqualified integer quantization in the presence of torsion is false. We have not extrapolated to bounded torsion denominators.

## 3. Pointwise rank assertions versus joint arithmetic scheme geometry

Here are two exact **synthetic rank-table** separations. They are sequences of finite matrices, not fixed-support convolution matrices for one group, so their role is to isolate the missing argument in a reduction to pointwise Lück/Atiyah.

* Let p_j be distinct primes, and let B_j=p_j I_j over Z. Divide ranks by j. For every fixed field the values eventually equal 1, giving a constructible, integer-valued pointwise limit identically 1 on Spec Z. But at characteristic p_j the discrepancy is exactly 1 for every j. Even pointwise integrality, pointwise convergence, and constructibility of the limit together do not imply simultaneous uniform convergence across characteristics.
* Let C_j(t)=(t−j!) I_j over Z[t]. For a fixed characteristic-zero field and fixed t, the rank is eventually 1 because the integers j! are strictly increasing for j≥2. In every fixed positive characteristic p, j!=0 for j≥p, so the normalized rank is eventually 0 at t=0 and 1 elsewhere. All fixed-field pointwise limits exist and are integer. But the limiting function is not constructible on Spec Z[t]: pull back to t=0. Its zero set is all closed primes of Spec Z, excluding the generic point. Every infinite constructible subset of Spec Z contains a nonempty open subset, which includes the generic point. Contradiction.

This is why the proposed limit space is the integer-valued constructible functions **with a simultaneous observation norm**, rather than a collection of unrelated pointwise limits. A proof that the actual group-ring structure forces these upgrades from Jaikin's axioms would be an important anti-collapse result, not a defeat to be concealed.

There is also a fixed, genuine noncommutative example showing characteristic-zero ranks alone cannot determine the missing mixed-characteristic strata. On H or any group, consider

    B_ℓ=[1 a; b ba+ℓ],       B_1=[1 a; b ba+1],

where ℓ is a prime. Their Schur complements are ℓ and 1. Over every complex tracial representation both ranks equal 2. In characteristic ℓ the rank of B_ℓ in any exact finite quotient model is 1, while that of B_1 is 2, exactly; in all other characteristics both are 2. For asymptotic permutation models the local multiplication errors vanish in normalized rank, so the same limiting values hold. Over H this follows also from the unconditional atlas theorem. The lost datum is a genuine arithmetic coefficient stratum, not an automorphic or cryptographic signal.

## 4. Why this is not yet a K-theory reconstruction

The following two actual countermodels must be kept separate from rank integrality.

### 4.1 Intrinsic kernel need not be norm-localized

For G=Z² Fourier transform gives C*_r(G)=C(T²). The row A=(u−1,v−1) has almost-everywhere kernel projection

    P = I₂ − A* A / (|u−1|²+|v−1|²).

Its trace rank is 1. Along v=1 approaching (1,1) the projection is diag(0,1); along u=1 it is diag(1,0). Thus it has no continuous representative. More sharply dist(P,M₂(C(T²)))=1/2 in the essential sup norm. An approximating continuous B with error δ has the same inequality at every point away from (1,1), by continuity there; the two axial limits both lie within δ of B(1,1) but are distance 1 apart. Hence δ≥1/2. B=I₂/2 attains this bound. A constant rank-one projection with the same trace exists, but it is not the actual kernel. ORSA asks for no norm-localized representatives.

### 4.2 All scalar dispersion can miss the higher index

Use the classical two-band Qi–Wu–Zhang model; no originality claim for that model. On T² let

    H_±(k)=sin k₁ σ_x ± sin k₂ σ_y +(1+cos k₁+cos k₂)σ_z.

Both have eigenvalues ±E(k) with E²=1+2(1+cos k₁)(1+cos k₂)≥1. Their normalized coefficient maps to S² have opposite degrees of magnitude one: for the plus model the north pole has preimages (0,0),(π,0),(0,π) of local degrees +1,−1,−1; changing the sign of the second sine reverses orientation. The negative eigenline bundles have first Chern classes of opposite nonzero degrees (sign convention irrelevant). Consequently H_+⊕H_- and H_+⊕H_+ have the same eigenvalue multisets pointwise, all scalar heat/determinant/trace moments and scalar spectral-projection ranks, yet first Chern numbers 0 and ±2.

Indeed H_- is the transpose of H_+, so matching symmetric matrix perturbations, including arbitrary independent diagonal sources, preserve their characteristic polynomials; small such perturbations preserve the gap and the distinct Chern classes by homotopy. This illustrates why identical scalar spectral atlases for tied or symmetric families cannot prove a Novikov/assembly conclusion. It does not show equality under *all* matrix-valued sources. In particular it is not an attack on CSSC's full coefficient family, and ORSA does not claim higher-index reconstruction.

## 5. Scope of the non-conjunction claim

The proposed law is a single limit in a joint coefficient/observation category. It includes a cross-characteristic specialization theorem (Reduction E) and uniform statements which are absent from separate pointwise formulations. §§1–3 prove the category-level separations and genuine necessity of the selected model topology. But they **do not** prove that the fixed-group ORSA statement is logically stronger than the full known Jaikin program plus general strong Atiyah; actual fixed-group uniformity might be implied by division-ring certificates. That is the most dangerous scientific anti-collapse path. A literal proof of independence from each unresolved pillar is unavailable. This is a gate, not a premise waved away by calling the architecture irreducible.
