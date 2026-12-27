# Derived grading and local-energy spectral screens

Original supporting derivations, not flagship conjectures. These screens are logically independent of the arithmetic audit.

## 1. A genuine derived K3 countermodel to unrestricted Lefschetz reconstruction

Let X be a projective complex K3 surface with Néron–Severi lattice U ⊕ <-2>. Such K3 surfaces exist by the primitive lattice embedding and surjectivity of the K3 period map: embed U as one hyperbolic plane of the K3 lattice, and a primitive root of square -2 in an E8(-1) summand, and choose a period avoiding the countable additional rational hyperplanes. The Néron–Severi lattice contains a positive vector, giving projectivity. The algebraic Mukai lattice is U² ⊕ <-2>, signature (2,3). The tensor autoequivalence by an ample L acts by exp(c1(L)); on the Mukai lattice its logarithm is cup product by c1(L). The cube vanishes by dimension; its square sends 1 to c1(L)²≠0. Thus the nilpotence index, and the largest unipotent Jordan block, is exactly 3.

**Theorem.** There is a genuine derived autoequivalence of this X whose action on the rational algebraic Mukai lattice has a unipotent Jordan block of size 5.

**Proof.** On V=Sym⁴(Q²) with e_i=x^(4−i)y^i, i=0,...,4, use the nondegenerate symmetric form

    B(e_i,e_j)=0 if i+j≠4,
    B(e_i,e_{4−i})=−12(−1)^i / binom(4,i).

This is the fourth symmetric power of the alternating pairing on Q², scaled by −12. Directly, the nilpotent derivations x∂_y and y∂_x are skew-adjoint for B (check adjacent antidiagonal entries using the binomial recurrence), and diagonal torus scaling preserves it. The two off-diagonal pairs are rational hyperbolic planes; B(e_2,e_2)=−2. Hence V is rationally isometric to U² ⊕ <-2>. The map y↦y+x, x↦x preserves B. Its logarithm x∂_y has a single block of size 5, since (x∂_y)^4 y⁴=24x⁴≠0 and its fifth power is zero.

Transport to the rational Mukai lattice. If the matrix T=1+N in an integral basis has rational entries, choose a positive integer m divisible by 4! times a common denominator D to the fourth power (D clears N). In T^m=sum_{r=0}^4 binom(m,r)N^r, every term is integral, since binom(m,r) is divisible by D^r. The same argument applies to T^(−m) with negative binomial coefficients, so T^m is an integral isometry. Raising it again to the finite order of its action on the discriminant group makes this action trivial; the Jordan block size is unchanged for any nonzero power in characteristic zero. By the discriminant gluing of the primitive algebraic Mukai lattice and its orthogonal complement, this isometry extends, by identity on the transcendental lattice, to an integral Hodge isometry of the full Mukai lattice. It preserves the orientation of its positive four-plane: the continuous real path exp(t log(T)) preserves the bilinear form and acts identically on the transcendental part. The orientation-preserving derived Torelli theorem for K3 surfaces (Huybrechts–Macrì–Stellari) realizes this integral Hodge isometry by a Fourier–Mukai autoequivalence. Its largest block is 5. QED.

This uses established K3 period, lattice and derived Torelli theorems; no 2026 preprint is load-bearing. The exact finite matrix calculation is checked by verify.py. A canonical maximal Jordan-size extraction from all categorical unipotent autoequivalences therefore cannot recover the geometric Lefschetz profile. It fails already in dimension two, not just in a pathological higher-dimensional moduli space. Restricting to autoequivalences identified in advance as tensoring by ample line bundles avoids the counterexample but reintroduces the geometric data one sought to reconstruct. No intrinsically categorical positivity filter with the required new Hodge or motivic reduction has been found. This is a rejection of one specific principle, not a rejection of derived Hodge invariance.

References: [Derived equivalences of K3 surfaces and orientation](https://arxiv.org/abs/0710.1645). Recent boundary: [Ma–Tu–Yang, On a conjecture of Orlov, 21 December 2026](https://arxiv.org/abs/2612.33890) reports counterexamples in dimension ≥3 to the specific line-bundle-twisted middle-Mukai-component correspondence, distinct from the broad Chow motive conjecture. [Fourfold Hodge invariance, 29 July 2026 working note](https://antieau.github.io/assets/pdf/fourfold_hodge_invariance.pdf) reports equality of Hodge numbers in dimension four. [Maulik–Shen–Yin](https://arxiv.org/abs/2601.20289) reports a homological-motive isomorphism for derived-equivalent K3^[n]-type varieties with some conditional Chow lifts. [Perry's categorical integral Hodge conjecture](https://www.cambridge.org/core/journals/compositio-mathematica/article/integral-hodge-conjecture-for-twodimensional-calabiyau-categories/26C09DC3D6B65897F14D6ADA7F259FF9) already provides the topological K-theory Hodge dictionary; replacing cycles by categorical K-classes alone is not an independent breakthrough.

## 2. Two genuinely locality-sensitive energy concentration statements

Throughout H=sum_{j=1}^m h_j on N qubits, 0<=h_j<=1, each term touches at most k qubits, each qubit in at most Δ terms; m<=Δ N (discard empty terms). A circuit depth d means layers of disjoint gates, each gate on at most two qubits, with arbitrary gate range. No geometric lattice assumption is used.

### 2.1 Commuting terms, product inputs and energy tails

**Theorem.** If the h_j commute and ψ=U|prod> with depth d, then for every ε>0,

    Pr_ψ[H <= E_ψ H−εN] <= exp(−2 ε² N/(Δ χ)),
    χ<=1+k Δ 4^d.

The same bound holds for the upper tail. In particular, on any commuting Hamiltonian family with an NLTS-type mean-energy separation ≥2εN from the desired low-energy band for all depth-d product-input circuits, the band's spectral overlap is at most exp(−c ε² N/4^d) at those depths. This statement by itself does not extend the range of depths for which the mean-energy gap is known.

**Proof.** Pull each term back through U. Its support is contained in a backwards light cone of at most k 2^d input qubits. Each input qubit influences at most 2^d output qubits and thus at most Δ 2^d pulled-back checks. Join checks when their input cones intersect; their graph has maximum degree at most kΔ4^d, hence a coloring with χ colors. All commuting terms have a joint spectral probability distribution; within a color the disjoint supports and product input give independent outcomes in [0,1]. If X_j is a check measurement outcome and μ_j its expectation, use Hölder with χ equal conjugate exponents:

    E exp(t sum_j(μ_j−X_j))
      <= prod_colors (E exp(χ t sum_{j in color}(μ_j−X_j)))^(1/χ)
      <= exp(χ t² m/8).

The last step is Hoeffding's bounded-variable lemma, obtained by the standard convexity bound for the moment-generating function of a centered variable in an interval of length one. Chernoff gives exp(−t εN+χ t²m/8); minimize at t=4εN/(χ m) to get exp(−2ε²N²/(χ m)); m<=ΔN. The proof applies to arbitrary continuous commuting spectra. QED.

**Obstruction.** Arbitrarily entangled stabilizer inputs invalidate the concentration step. The GHZ stabilizer state of N qubits against H=sum_i(1−Z_i)/2 gives outcomes 0 and N each of probability 1/2, despite a mean N/2. The variance is N²/4. Thus a uniform stabilizer-input energy-tail bound cannot be invoked just by using that each term is local. Appending extra qubits and measuring correlations may generate shared randomness across the colors. If one fixes a product spectator and the projector is P_active⊗I, discarding the spectator preserves the active test, but that does not remove the arbitrary-stabilizer-input issue.

### 2.2 Exact stationary stabilizer witness variance

**Theorem.** If a pure stabilizer state s globally minimizes <s,Hs> among all stabilizer states on these N qubits, then

    Var_s(H) <= sqrt(2) k Δ sum_P |c_P| <= sqrt(2) k Δ 4^k m,

where H=sum_P c_P P is its expansion in Hermitian Pauli strings. For an energy within ηN of the optimum replace kΔ by kΔ+ηN. Consequently for exact minimizers Var_s(H)=O_{k,Δ}(N), and for near minimizers Var_s(H)/N²=O_{k,Δ}(η+1/N).

**Proof.** For a pure stabilizer state, Pauli images with different stabilizer syndromes are orthogonal, and in each syndrome the images span a one-dimensional space, up to phase. For every nonzero syndrome represented by some Pauli term in H, choose a representative P of weight at most k. Put a=<s|P H|s>. The states s and Ps are orthonormal. The four normalized states (s±Ps)/sqrt(2), (s±iPs)/sqrt(2) are stabilizer states: their common stabilizer subgroup is the kernel of the nontrivial Pauli syndrome character, of rank N−1, and they are respectively the logical X and Y eigenvectors in the resulting logical two-dimensional stabilizer code. Equivalently, the real superpositions are fixed by ±P, and the imaginary ones by the appropriate Hermitian signed product of P and an anticommuting member of the stabilizer of s. Testing both signs of each superposition against global minimality yields

    |Re a|, |Im a| <= (<s|P H P|s>−<s|H|s>)/2 <= kΔ.

Indeed only terms intersecting supp(P) can change and the difference of their expectations is at most 2 per term (the sharper bound 1 is available for positive contractions). For ηN-near minimality the right-hand side increases by ηN. Since the syndrome vectors are orthonormal, the variance is the sum of |a|² over the nonzero classes. Also sum_classes |a| <= sum_P |c_P|, by the triangle inequality within each class. Thus Var <= max_class |a| sum_class |a|, giving the bound. Each k-qubit h_j has at most 4^k Pauli coefficients with |c|<=1 by normalized trace; the last inequality follows. QED.

This handles entangled optimal stabilizer states without assuming lightcone independence. If one conjugates H by a fixed-depth circuit, its terms remain bounded-locality and bounded-degree with changed constants; the result also holds for an optimal stabilizer input to that fixed circuit. The GHZ example is not a minimizer. The result does not constrain all high-energy stabilizer states' spectral tails, and a variance bound is not a uniform exponentially small postselection success probability.

### 2.3 Admission decision

A candidate canonical quantity, negative log maximal overlap of a low-energy spectral projector with depth-d circuits on stabilizer inputs, is invariant under adding a bounded-depth preprocessing circuit up to shifting d. It correctly assigns zero cost at the appropriate bounded depth to the entire shallow CNOT family from XV, including the parity-cycle and square-lattice examples, when the projector contains their actual ground states. But a conjectural positive lower bound for this quantity is in the quantitative no-low-energy-trivial-magic (NLTM)/long-range magic corridor. Even a stretched-exponential overlap bound would not supply a uniform QMA-hard constant optimization gap, nor a superlogarithmic circuit-depth lower bound unless stated at those depths. The actual lightcone result loses control at 4^d comparable to N. The minimizer lemma cannot repair that loss.

Literature firewall: [Extensive long-range magic in non-Abelian topological orders](https://arxiv.org/abs/2605.15150) reports strong non-Clifford/stabilizer separation after shallow local circuits, and [arXiv:2609.40220](https://arxiv.org/abs/2609.40220) reports an NLTM construction. These are distinct from a general Quantum PCP reduction. We do not nominate a separate flagship on these grounds. The two exact concentration statements serve as support and as boundaries for future multi-copy/noncommuting proposals.
