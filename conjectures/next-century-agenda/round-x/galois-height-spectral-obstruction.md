# Small points with full symmetric Galois monodromy: an obstruction to height-spectrum rigidity

**Original research derivation, 27 December 2026.** Unconditional theorem using classical adelic arithmetic ampleness, not a new Lehmer conjecture or a claim of priority. The attempted Galois-Orbit Regulator Gap (GORG) is **refuted**, not nominated.

## 1. The canonical object and the failed conjecture

Let E/K be an elliptic curve over a number field, O its identity, and L=O_E(O) with its cubical canonical adelic metric. Use the canonical quadratic height h associated with L (a change to twice this normalization changes only constants). For a non-torsion point P of degree D=[K(P):K], enumerate its distinct K-conjugates P_i. Define

$$H(P)_{ij}=\langle P_i,P_j\rangle=\tfrac12(h(P_i+P_j)-h(P_i)-h(P_j)).$$

The positive semidefinite Gram operator on the Euclidean permutation module of the orbit is canonical up to orthogonal permutation. Its rank r is the rational rank of the span of the P_i modulo torsion. Its trace is D h(P). If A is the integral coordinate matrix of the P_i in a basis of the lattice they generate modulo torsion, and B is the positive height Gram matrix of that basis, then H=A^t B A and

$$\det^+H=\det B\,\det(AA^t).$$

This follows because the nonzero eigenvalues of H are those of B^(1/2) AA^t B^(1/2). Unlike the determinant of an arbitrarily selected independent subset of conjugates, the pseudodeterminant is intrinsic.

The tempting conjecture was a uniform positive lower bound c(E/K) on (det^+ H)^(1/r). By arithmetic-geometric mean it would force D h(P) >= r c, including elliptic Lehmer and, much more strongly, a uniform positive height on almost full-rank Galois orbits. It also survives full division packets: if all m² preimages of Q are considered with their conjugates, each height coordinate is divided by m, while the multiplicity increases m², leaving positive eigenvalues unchanged. Such a packet need not be a single orbit; we do not assume transitivity.

The following theorem refutes the conjecture, including for each fixed non-CM E/Q, and shows why even maximal Galois representation rigidity does not prevent spectral collapse.

## 2. Main theorem

**Theorem.** For every elliptic curve E/K and every epsilon>0, for every sufficiently large odd integer n there is a closed point P of E of degree n over K with:

1. 0<h(P)<epsilon;
2. Galois permutation group S_n on its n conjugates;
3. sum of the n conjugates equal to O, and no other rational linear relation modulo torsion except multiples of that sum.

Its Gram operator is exactly

$$H(P)=\frac{n}{n-1} h(P)\left(I_n-\frac{J_n}{n}\right),\qquad r=n-1.$$

Consequently along a sequence with epsilon decreasing to zero, the geometric mean of the positive eigenvalues tends to zero even though r/D tends to one. All positive eigenvalues are equal; the failure does not arise from a tiny isolated eigenvalue, bad conditioning, CM, or a reducible orbit representation. No positive rank-refined bound h(P)>=c(r/D)^alpha with fixed finite alpha>=0 can hold for every non-torsion point.

### 2.1 Sections with small canonical norm and prescribed congruences

The normalized canonical metrized line L is semipositive and h_L(E)=0. Indeed multiplication by m has degree m² and pullback metrized line is L^(m²); applying the projection formula to its arithmetic self-intersection gives m² h_L(E)=m⁴ h_L(E). All point heights are nonnegative. Shift the archimedean metrics by exp(-epsilon/2). This adds epsilon/2 to each normalized point height and epsilon/2 to the normalized height of E, while preserving semipositivity. Thus all subvarieties have positive height.

We use the arithmetic Nakai–Moishezon theorem for adelic Cartier divisors: a semipositive metrized ample line with all subvariety heights positive has a K-basis of strictly small sections in every sufficiently high tensor power. This is the classical Cartier case of Zhang, *Positive line bundles on arithmetic varieties* (JAMS 8, 1995, Thm. 4.2), or the continuous-metric version explained in Ballay, [Nakai–Moishezon criterion for adelic R-Cartier divisors](https://fballay.perso.math.cnrs.fr/ArithmeticNMcriterion.pdf), Thm. 1.1 and Remark 3.12. In particular it supplies a K-basis s_1,...,s_n of H^0(E,L^n), with finite canonical sup norms <=1 and all archimedean canonical sup norms <exp(epsilon n/2). Riemann–Roch gives dimension n. These are K-basis sections, not necessarily an integral basis.

Write Lambda_n for the lattice in H^0(E,L^n) of sections with all finite sup norms <=1. At finite places these are compact open local lattices, since the continuous nonarchimedean sup norm is equivalent to a coordinate norm. At all but finitely many places they are the standard model lattices. The global lattice is full, and its localizations/completions give those local lattices by weak approximation. At good reduction primes the canonical metric is the model metric of the smooth elliptic scheme with the identity divisor (rigidified along the identity), so reduction of this local lattice is the full H^0(E_v,L_v^n): for n>0, H^1 on the special fiber vanishes, hence proper cohomology and base change gives surjectivity. We may in any case take good primes outside the finite exceptional set of the canonical adelic metrics.

Here is why prescribed reductions and near-zero height can coexist. Choose any fixed finite set of such primes and specify a section modulo each. CRT on Lambda_n yields a lift u in Lambda_n. Choose a positive rational integer M contained in each selected prime ideal. Take a fixed integral basis eta_1,...,eta_d of O_K over Z, d=[K:Q]. The elements eta_j s_i form a Q-basis of the ambient section space and a real basis after extending scalars to R (all archimedean embeddings together). Subtract integer multiples of M eta_j s_i from u to reduce the real coordinates to [-M/2,M/2]; the result v is still in Lambda_n and retains all specified reductions. Its archimedean canonical sup norm is bounded by

$$\max_{w|\infty}\|v\|_{w,\sup}\le C_{K,M}\, n\, e^{\epsilon n/2}<e^{\epsilon n}$$

for n sufficiently large. Here C depends only on M and the integral basis. This argument does not silently assume small K-basis sections generate Lambda_n integrally.

### 2.2 Finite-field trace fibers and desired cycle types

Let E_0/F_q be the reduction at a good place and F the q-power Frobenius. The trace map T_k=1+F+...+F^(k-1) is a nonzero isogeny: (F-1)T_k=F^k-1 is nonzero. For t in E_0(F_q), choose any geometric preimage under T_k; the displayed identity forces it into E_0(F_{q^k}). Hence T_k from E_0(F_{q^k}) onto E_0(F_q) is surjective and every fiber has exactly

$$\frac{\#E_0(\mathbb F_{q^k})}{\#E_0(\mathbb F_q)}$$

points. Those in proper subfields are at most sum_{d|k,d<k} #E_0(F_{q^d}) = O_q(k q^(k/2)). The Hasse bound gives fibers asymptotic to q^k/#E_0(F_q), so every prescribed trace is attained by an exact degree k point for all k sufficiently large.

Fix three good places with distinct residual characteristics p,q,r, with the third residue field large enough that there is a degree-two point (Hasse bound). Prescribe the following reduced effective divisors on their special fibers:

- at the first place: one degree n closed point of trace O;
- at the second: one degree n-1 point of trace O, together with O;
- at the third: a degree 2 point R, together with a degree n-2 point of trace -Tr(R).

For odd n sufficiently large all chosen points have distinct support within each divisor. The group-law sums are zero, so by the identification Pic^n(E_0) with E_0 after subtracting nO each divisor is linearly equivalent to nO. They are zero divisors of rational sections over the residue fields (the triviality of the degree-zero line bundle and Hilbert 90 remove any scalar descent issue).

Use Section 2.1 to lift these three sections. The section has a reduced zero divisor of degree n at each chosen place. Its local zero scheme is an effective relative Cartier divisor, finite flat over the local DVR: nonzero reduction gives flatness, properness and the zero-dimensional fibers give finiteness. Its reduced separable special fiber makes it finite étale. The generic divisor therefore has n distinct points, and the Galois permutation group contains Frobenius elements of cycle types (n), (1,n-1), and (2,n-2). The n-cycle makes the generic divisor irreducible over K. The (n-1)-cycle makes the transitive group 2-transitive (its fixed-point stabilizer is transitive on the others). Since n is odd, the (n-2)-th power of the last permutation is a transposition. Conjugation under a 2-transitive group supplies every transposition, so the group is S_n.

### 2.3 Height inequality, non-torsion, Gram identity

For the canonical norm on L^n, the adelic intersection recursion on a curve reads

$$0=n h_L(E)=h_L(\operatorname{div}v)-\sum_w n_w\int_{E_w^{an}}\log\|v\|_w\,c_1(\bar L)_w.$$

Each positive measure has mass deg L=1, and the normalized place weights n_w above infinity sum to one. All finite log sup norms are <=0 and the arch bound is <epsilon n. Thus h_L(div v)<epsilon n. Its divisor is the single closed point P of degree n, giving h(P)<epsilon. This uses the mixed-degree recursion (one section of L^n, one copy of L), not n² times an intersection or a pointwise bound at a zero of v. See Ballay, [equation (3.2)](https://fballay.perso.math.cnrs.fr/ArithmeticNMcriterion.pdf) and multilinearity.

If P is torsion of order N, at the second place some conjugate reduces to O. Prime-to-q torsion injects under good reduction, so N is a power of q. At the third place a conjugate reduces to a degree-two point over its residue field F_Q². Since r differs from q, the entire N injects and divides #E_0(F_Q²), bounded independently of n. There are finitely many such torsion points. For sufficiently large n this is impossible. Thus h(P)>0.

The divisor class nO gives the exact relation sum P_i=O. The full symmetric group acting on Q^n splits it into trivial and irreducible standard submodules. The equivariant map e_i -> P_i modulo torsion annihilates the trivial line and is not zero. It is injective on the standard module, giving rank n-1 and the asserted relation statement. More directly, the diagonal heights are all h(P), all off-diagonal entries are equal by 2-transitivity, and each row sum is zero. Thus off-diagonal entries are -h(P)/(n-1), giving the exact Gram formula. This completes the proof.

## 3. Why this is stronger than a poorly conditioned example

Even without the theorem one can make a single positive eigenvalue small: choose a rational non-torsion Q, take a K-rational function with pole divisor (n-1)O+Q by Riemann–Roch (avoid the two one-pole-lowering proper subspaces), and specialize a degree n irreducible fiber by Hilbert irreducibility. Its sum of conjugates is Q, so the constant-vector eigenvalue is h(Q)/n. This does not refute a pseudodeterminant gap, since the other eigenvalues could compensate. Our theorem makes **every** positive eigenvalue small at once, while the rank is maximal modulo the trace relation.

For comparison an actual two-element orbit can have two positive eigenvalues: P=Q+R with Q rational and R non-torsion in a quadratic extension, conjugate R=-R; if Q and R are non-torsion, orthogonality follows by invariance. The eigenvalues are 2h(Q),2h(R). Full division packets preserve those eigenvalues when the entire packet is used. None of these tests protects a universal gap from the small-section construction.

## 4. Scope, exact calibration, and next questions

The proof is an existence theorem, not a numerical search over small-degree points. The accompanying script verifies exact finite-field counting inequalities using the Frobenius recurrence on two explicitly non-CM elliptic curves at three good primes, checks permutation-cycle and Gram identities and prints all assumptions of its finite tests. No script establishes the asymptotic Arakelov theorem. The proof above supplies it.

The central theorem does **not** disprove ordinary elliptic Lehmer: no estimate is claimed for the dependence of the threshold n_0(epsilon) on epsilon; in particular n h(P) need not tend to zero. The most meaningful remaining question is the exact *rate* of cheap symmetric-monodromy point construction, with both an arithmetic-intersection upper bound and the usual height lower bounds. A uniform determinant bound of order 1/r rather than a constant is logically viable but is not nominated: it would be too close to a new quantitative Lehmer variant without additional consequences.

Recent nearby claims: [Mello, Nov. 2026, arXiv:2611.32749](https://arxiv.org/abs/2611.32749) claims a D^(-1-o(1)) elliptic height bound at a supersingular prime; [Goel, Dec. 2026, Hexagon:2612.04114v2](https://hexagonmath.org/2612.04114v2) concerns relative Lehmer up to epsilon. Neither is used in our proof, and neither a lower height bound with degree dependence nor a relative torsion-field bound rules out h(P)->0 with degrees going to infinity. Zhang's 1995 positivity theorem, the standard canonical metric, ordinary CRT and finite-field elliptic group theory suffice. Priority for this particular combination is not asserted; an independent literature and specialist review remains necessary.

**Disposition:** GORG is withdrawn before admission. This is a structural negative theorem about canonical arithmetic spectra, not an SSS conjecture, not a solution of Lehmer, and not a new numbered millennium problem.

Closest methodology: François Charles, [Arithmetic ampleness and an arithmetic Bertini theorem](https://arxiv.org/abs/1703.02481), proves asymptotic irreducibility for small sections and explicitly motivates small sections beyond ordinary Hilbert irreducibility. Our particular conclusion combines positivity with *prescribed* three Frobenius cycle types, non-torsion, degree-by-degree approximation, and an exact standard-representation height Gram identity. It is not merely irreducibility of a small section.
