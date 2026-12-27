# Topology and rational identity testing after the counterexample

## 1. Correction of the proposed torsion-rank pillar

For a finite CW complex X with torsion-free sofic fundamental group G, let X_i be a finite Farber cover of degree N_i. Define r_j,p=dim_Fp(Tor H_j(X_i;Z)/p Tor), and r_j,0=0. The universal coefficient theorem gives

    b_j(X_i;Fp)−b_j(X_i;Q)=r_j,p+r_{j−1,p}.

The proposed conclusion sup_p r_j,p/N_i→0 is false even with G=Z, where the full ORSA law was proved in Round XXXII. Take X=S¹∨M(Z/2,j) for j≥2. Every n-sheeted connected cover consists of a circle with n copies of the Moore space attached, so H_j tors=(Z/2)^n. The normalized 2-rank is exactly 1 for every n. This is a direct refutation of the requested inference, not a refutation of ORSA for Z.

It is not rescued by requiring asphericity. Avramidi–Okun–Schreve, *Mod p and torsion homology growth in nonpositive curvature*, https://arxiv.org/abs/2003.01020 (Theorem 1 and corollaries), compute mod-p homology growth for right-angled Artin groups A_L via the reduced homology of their finite flag complex L. For a flag triangulation of RP², rational reduced homology vanishes and mod-2 reduced homology has rank one in degrees 1,2. Thus along residual normal chains the normalized 2-Betti and 3-Betti differences both tend to one, and by the UCT recursion the normalized 2-rank of H₂ torsion tends to one. The Salvetti complex is a finite aspherical CW model. More generally, barycentrically subdivide a wedge of Moore spaces M(Z/p,2) of any specified finite multiplicities m_p. The same computation gives in degree 3 an arbitrary prescribed finitely supported nonnegative integer normalized torsion-rank vector (and zero away from that degree). No rank atlas can force this vector to vanish.

The stronger manifold boundary is documented in Avramidi–Okun–Schreve, *Edge subdivisions and the L²-homology of right-angled Coxeter groups*, https://arxiv.org/abs/2411.08009 (JLMS 2026, DOI 10.1112/jlms.70626, §5.2). Their odd-prime locally CAT(0) closed manifold examples in dimension 14 give rational Singer but positive torsion-rank growth in degree 7 on cofinal p-group chains. This is a prior result, not a new proof of a universal torsion theorem.

## 2. The exact conditional replacement (and an unconditional tail)

Suppose a fixed X and a fixed Farber family do have normalized rational and mod-p ranks converging for every p, with integer limiting Betti numbers. Under ORSA this would hold on every such family, but the general axiom is false. The differences Δ_j(p)=lim (b_j(Fp)−b_j(Q))/N_i are nonnegative integers. The UCT recurrence with t_{−1}=0 gives integer nonnegative limits t_j(p)=Δ_j(p)−t_{j−1}(p).

For each cellular boundary d_j, choose a uniform row norm bound C_j for its integral finite-cover matrices. The determinant argument in observer-equivalence.md implies

    0 ≤ (b_j(Fp)−b_j(Q))/N_i ≤ K_j/log p

with K_j=min(c_j,c_{j−1})log C_j + min(c_{j+1},c_j)log C_{j+1}. Thus for p>exp(K_j) any integer limiting Δ_j(p) must be zero. This conclusion needs only pointwise existence and integrality with fixed input, not ORSA uniformity. Splitting at a finite prime cutoff gives convergence uniformly over all primes to t_j(p); in particular sup_p r_j,p/N_i converges to max_p t_j(p), **not necessarily zero**.

A stronger ℓ¹ conclusion uses torsion size. The torsion subgroup of H_j is the torsion subgroup of coker(d_{j+1}): the quotient by H_j embeds in the free group im(d_j), hence is torsion-free. For nonzero rank r of d_{j+1}, the order of its torsion cokernel is the gcd of all nonzero r-minors (Smith form); any chosen nonzero minor is ≤C_{j+1}^r. Consequently log|Tor H_j|≤K'N_i. Since Σ_p r_j,p log p ≤ log|Tor H_j|, we have

    Σ_{p>P} r_j,p/N_i ≤ K'/log P.

The normalized full prime-rank vectors converge in ℓ¹ to the finite-support vector t_j under the pointwise hypotheses. The same proof works with weights w(p)=o(log p). There is no convergence theorem here for prime-power lengths, logarithmic torsion size, or analytic torsion.

In particular the unconditional tail bound is compatible with a positive exponential torsion growth rate (e.g. the predicted volume/(6π) in hyperbolic 3-manifold towers): a cyclic group of order 2^floor(cN) has p-rank 1 but logarithmic order asymptotic c(log 2)N. A prime of exponentially large size is another possibility.

The free-group fixed-p failure of rank approximation yields something stronger than the failure of vanishing. Lift the matrix M in free-counterexample.md from FpH to ZH and form a wedge of circles and row-count many 2-spheres, attaching 3-cells corresponding to columns (using π₂ of the wedge as a free ZH-module). In finite covers H₃ is a free kernel and H₂ is the cokernel. Along the low-nullity residual chain the rational normalized H₃ rank is at most its mod-p counterpart tending to zero. Classical rational Lück approximation transfers this rational zero limit to the high-nullity chain. By UCT in degree 3 (H₃ has no torsion), normalized p-rank of H₂ torsion is exactly the difference of those two H₃ Betti numbers. Thus the same fixed finite complex has normalized p-torsion rank zero along one residual chain and bounded away from zero along another. This is a consequence of the cited December 22 construction, not a newly invented independent counterexample to Lück.

## 3. Finite determinantal realization is a finite-description theorem, not automatically an algorithm

In a restricted class where ORSA holds, select one accurate finite permutation observer for a given finite universal pencil with δ<1/2. Every rank fiber is then read by commutative minors over Z (or Q for a char-zero-only atlas), exactly as in the equivalence theorem. Over a field where an observer division closure exists and identifies with the intended division ring D_k(G), noncommutative rational identity testing with a fixed rational-expression template reduces to such pencils. Make a linear representation r=u B⁻¹v recursively: constants or group elements use B=(1); sums use diagonal block matrices; products use triangular block matrices with off-diagonal −v₁u₂; inversion of a nonzero expression uses the Schur complement of [[B,v],[u,0]]. The representation and all denominator-domain tests have bounded matrix size and fixed support for a fixed expression template. Where defined, r=0 iff rank([[B,v],[u,0]])=rank(B), by invertible row and column elimination. Test inversion domains recursively; a formal expression can be undefined. This uses a finite collection of integral pencils, or their block direct sum with separately retained minors. It is not a single universal finite matrix for every input size. General group algebras need not have a canonical Cohn free field, so the intended division ring must be specified and the identification proved.

Even in an RF finitely presented group, constructibility plus existence of an accurate observer does not provide a terminating way to find it. One can enumerate finite generator permutations satisfying the relators and form successive finite products of all quotient images. The resulting recursive normal tower is residual and cofinal. Conditional ORSA implies rounded rank schemes eventually stabilize to the true atlas. Each candidate scheme can be computed by minors; equality of reduced schemes can be tested using radical ideal membership (f in sqrt(I) iff 1 belongs to (I,1−uf)). But finite repetition does not certify eventual stabilization. This is a limit algorithm, not an effective bound on R,ε or maximum model size. For an effectively presented sofic group with decidable word problem one can instead enumerate arbitrary approximate finite observers satisfying the finitely many local tests. No uniform algorithm for arbitrary recursively presented RF groups follows: the presentation <g | g=1 if Turing machine e halts> describes either Z or the trivial group, so computing rank(1−g) would decide halting. This does not establish undecidability for the finite-presentation RF promise.

For free groups the free-field finite blow-up atlas is already available in all characteristics independently of ORSA; in positive characteristic it cannot be identified with the ranks of every sofic observer. The F₂ counterexample makes that distinction decisive. No new general effective RIT pillar is claimed.

## 4. A fully geometric higher-signature blindness theorem

Take N₊=CP²#CP² and N₀=CP²#overline(CP²); each has a CW structure with one 0-cell, two 2-cells and one 4-cell, and zero cellular differentials. Set M₊=N₊×T² and M₀=N₀×T², with classifying maps f given by projection to T²=BZ². The Z[Z²]-cellular boundary chain complexes are isomorphic, by tensoring the identical zero-differential complexes with the torus universal cover complex. All ordinary ranks, field specializations, finite-cover ranks and rank-based homology observables coincide. But if ω is the integral orientation class of T², then

    <L₁(M₊) f₊*ω,[M₊]> = σ(N₊)=2,
    <L₁(M₀) f₀*ω,[M₀]> = σ(N₀)=0.

This follows from the signature theorem in dimension four and multiplicativity of the L-class, since T² has trivial tangent bundle. Therefore even exact full cellular boundary rank data cannot recover higher signatures or the intersection pairing. This is not a counterexample to Novikov: the spaces are not oriented-homotopy equivalent. It establishes an information boundary. A positive topology architecture would have to incorporate oriented Poincaré duality pairings, index classes and their functorial behavior, not merely ranks of the original boundary matrices. Neither the asserted Singer concentration nor Baum–Connes follows from such blindness or from a loss of characteristic-p approximation. Round XXXII clock-shift and QWZ barriers remain valid; no ad hoc added K-class axiom is counted as a second independent pillar.


More precisely Fatou applied to the weighted prime-rank sum gives Σ_p t_j(p)log p≤K', so every prime in the support satisfies p≤exp(K') and Σ_p t_j(p)≤K'/log 2. Also liminf log|Tor H_j|/N_i≥Σ_p t_j(p)log p. These sharpen the explicit exceptional prime bound without assuming a rate of convergence.

The Moore-space construction also gives exact torsion-exponent blindness: replace p by p^a in its one cellular differential. Every field-valued rank in every cover remains identical for all a≥1, while normalized log torsion changes from log p to a log p.
