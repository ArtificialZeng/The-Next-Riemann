# Fixed-multiplicity theta currents: exact visibility and blindness

Let (L,G) integral positive lattice rank r, commuting integral G-self-adjoint tuple M. Orthogonal joint projectors P_I define T(k;I)=Σ_{||v||²_G=k}||P_I v||²_G. Summing windows gives k a_L(k), a_L shell count. This is trace of P_I against shell moment tensor S_k=Σv⊗_G v, not the entire split energy law. Normalization: joint empirical multiplicities divided by r, metric determinant det G, Hermite min squared norm/(det G)^{1/r}. No basis choice within repeated eigenspace.

## 1. All-shell first-current collapse on root lattice families

**Theorem 1.** A_n (in its sum-zero hyperplane), D_n (n≥3), E8, E8⊕E8 and D16⁺ have S_k=(k a_L(k)/r)I on every shell. Consequently for *any* commuting self-adjoint tuple T(k;I)=k a_L(k) rank(P_I)/r; complete first-energy currents add nothing beyond scalar theta and empirical law on these models.

Proof. S_k commutes with every lattice isometry. A_n coordinate permutations force constant diagonal/offdiagonal in ambient, scalar on hyperplane. D_n signed permutations force diagonal scalar; D_n⁺=D_n∪(h+D_n), h=(1/2,…,1/2), n divisible by8, is preserved by even sign changes and permutations. Flip i and a third index to kill ij offdiag, permute to equalize. E8=D8⁺; E8⊕E8 has independent block isometries/full negation and exchange equal blocks. Trace fixes scalar. QED.

## 2. Same theta and every first-current, different split theta

**Theorem 2.** On L1=E8⊕E8 and L2=D16⁺ take same mark M=diag(+1^8,−1^8), integral for both (eight sign flips preserve half coset). Both det=1, minimum2, Hermite2; identical ordinary theta and operator laws, thus all T identical, but complete split theta differs by exact square:
$$
\Theta_{1}(X,Y)-\Theta_{2}(X,Y)=\tfrac12[B(X)^4 C(Y)^4-C(X)^4 B(Y)^4]^2,
$$
where Θ=Σ_v X^{||P_+v||²}Y^{||P_-v||²}, A(X)=Σ_m X^{m²}, B(X)=Σ_m (−1)^m X^{m²}, C(X)=Σ_m X^{(m+1/2)²}. Root shell k=2 has sector energy counts (0,1,2)=(240,0,240) vs (112,256,112). Quadratic-in-energy current Σ||P_+v||⁴ =960 vs704, gap256, yet first moment480 identical.

Proof. D_n index2 in Z^n, adjoining h halves covolume (2h∈D_n), integral even when n divisible8. Norm2 roots ±e_i±e_j; E8 has 128 additional half roots with even minus signs. D16⁺ half coset norm≥4. By parity Θ_E8(X)=(A^8+B^8+C^8)/2 (alternating half series zero under m↔−m−1), Θ1 product, Θ2=[A(X)^8A(Y)^8+B(X)^8B(Y)^8+C(X)^8C(Y)^8]/2. Quartic identity A^4=B^4+C^4 via H/2 (symmetric Hadamard rows 1111,11−1−1,1−11−1,1−1−11): orthogonal involution bijects odd-sum integer four-vectors with half-integer parity-even coset, since sum images=2z1, inverse sends half parity-even to integers of odd sum. Flip one sign interchanges half parity classes; hence A^4−B^4=C^4. Write u=B(X)^4,v=C(X)^4,U=B(Y)^4,V=C(Y)^4; substitute A^4=u+v and expand giving square. At X=Y zero, proving scalar equality. Counts D16 roots split 2·8·7 per block and 4·8² cross. QED.

Adjoin polynomial marks in M if desired. Classical scalar theta collision credited (e.g. [2105.07868 §5.2](https://arxiv.org/pdf/2105.07868) Gaussian-core Hessian differences and [1910.05226](https://arxiv.org/pdf/1910.05226) Jacobi theta distinctions), not invention of lattices. The split square and specific all-shell first-moment boundary are exact consequences.

## 3. Multiplicity-one independent joint information on actual trace ideals

**Theorem 3.** There are actual canonical trace ideals with complete identical joint empirical laws, full ordinary theta, determinant and Hermite but distinct T at shortest shell, even for independent generators and every joint eigenspace one-dimensional.

K=Q(√2), λ=3+√2, L=λ Z[√2], bare trace Tr(vw), basis λ,λ√2. G=[[22,24],[24,44]], det392. M multiplication by √2 =[[0,2],[1,0]], M′=−M. Both preserve L/self-adjoint, law ±√2 each once, same metric. For integral coords a,b,
q=22(a+12b/11)²+(196/11)b².
For |b|≥2 exceeds18, b=0 min≥22 nonzero; b=±1 nearest a=−b gives18 and no other tie. Thus shortest vectors ±λ(1−√2)=±(1−2√2). Mark +√2 selects opposite embedding after relabel, currents 2(1−2√2)²=18−8√2 vs18+8√2.

Extend K′=Q(√2,√3), L′=λ Z[√2,√3], trace Gram diag(2G,6G), det144·392², min36 with same ± shortest vectors. Tuples multiplication (√2,√3) vs(−√2,√3), both commute and realize all four sign pairs each once. Singleton (+√2,+√3) gives 18−8√2 vs18+8√2, despite complete marginal invariants. Not a fake weighted trace: actual integral ideal with ordinary field trace. Direct sums multiply shortest current by number copies (all others zero) and preserve empirical law, giving any prescribed fixed multiplicity. This is an actual finite marked nonreconstruction; not logical separation between general conjectures.

## 4. Round L critical pullback order: discriminant and visible shell

Let R0 integral order in totally real field degree D, A,B in R0 with σ(A)>0, σ(B)>√σ(A) at all real embeddings. R=R0[x,y]/(x²−A,y²−B−x), monic free rank4 relative order, four real distinct roots in each fiber (use product trace if not field). Relative trace Gram on 1,x,y,xy is
$$
G_{rel}=4\operatorname{diag}(1,A)\oplus4\begin{pmatrix}B&A\\A&AB\end{pmatrix},
\qquad\det G=(\operatorname{disc}R_0)^4 N_{K_0/Q}(256 A^2(B^2-A)).
$$
Sum evaluations over four roots: odd y terms zero, Tr x²=4A, Tr y²=4B, Tr xy²=4A, Tr x²y²=4AB; yields Gram, positive and determinant. For absolute trace change to real embeddings using embedding matrix U of R0 in each coordinate, det transformation squared=(det U)^8=disc^4. Multiplication operators commute and trace self-adjoint. Applies to Round L A=3+u,B=5+v with all conjugates u,v∈[-2,2].

In any genuine totally real field order rank N, Tr(v²)≥N|Norm(v)|^{2/N}≥N by AM–GM for nonzero integral v. Equality implies all abs conjugates1, so v²=1 and ±1. Bare order min squared N, Hermite N/disc^{1/N}, T(N;I)=2rank P_I. Does not apply to arbitrary ideal or product with zero divisors.

For R0=Z, integers A≥2,B≥A+1, squared norm v=a+b x+c y+d xy =4(a²+A b²+B c²+2Acd+ABd²). **Exact shell 4B** consists of ±y and conic a+b x with a²+Ab²=B: complete square B(c+Ad/B)²+A(B²−A)d²/B, >B if d≠0 since (A−1)B²>A². d=0,c≠0 forces ±y; else conic. On x=±√A windows the conic contributes equally by sign change b; ±y yield 4(B±√A), difference8√A. A=3,B=5 yields quartic field (5+√3 cannot be square in Q(√3) since norm22 nonsquare), conic empty, exact T(20;x±)=20±4√3. A first visible shell reveals branch coupling y²=B+x, not arbitrary independent spectral permutations.

These calibration theorems delimit first shell versus all-shell/higher moments. They do not supply an independent packing or full JASR reduction.

## 5. A growing-degree generic multiplicity-one separation

The example §3 is not confined to nongeneric low-degree laws. Let β=ζ_p+ζ_p^{-1}, γ=ζ_q+ζ_q^{-1} for distinct odd primes p,q→∞, F=Q(β,γ), D=[F:Q], R0=Z[β,γ]. Cyclotomic compositum is unramified at2, so disjoint from Q(√2) ramified at2. On I=(3+√2)R0[√2] in K=F(√2), use canonical trace G and marks (√2+β,γ) vs (−√2+β,γ). First coordinate distinguishes √2 sign and β embedding: cancellation of unequal sign with cyclotomic difference would put 2√2 in F∩Q√2=Q; within sign β conjugates distinct. Combined with γ, all D·2 embeddings distinct, so multiplicity one. Joint empirical laws identical, limit is half the two √2-translated arcsines times independent γ-arcsine, full dimensional/absolutely continuous, hence actual polynomial-generic single-orbit laws with all conjugates uniformly bounded.

For v=(3+√2)(u+√2 v_0), u,v_0∈R0, set w=u+v_0. Norm²=Tr_F[22w²+4wv_0+18v_0²]≥Tr_F(20w²+16v_0²), difference 2Tr_F(w+v_0)². Nonzero integral w or v_0 each has Tr(square)≥D by AM–GM. Both nonzero gives ≥36D; w only ≥22D; w=0 yields18Tr(v_0²)≥18D, equality only v_0=±1. Thus unique shortest vectors ±(1−2√2) (sign interchange harmless), shell k=18D. Normalize shortest-shell current by k a_I(k)=36D to probability. Each embedding sign σ=±1 has relative weight (9−4σ√2)/(18D) under first mark σ√2+β, and reversed weight for flipped mark. The normalized marked laws converge to distinct mixtures with mean difference exactly 16/9 (the mean β=−2/(p−1) common and cancels). Lattice, determinant, Hermite invariant and complete ordinary theta identical at each index because the lattice is literally the same. Thus marked information loss persists in genuine growing-degree generic JASR sequences even at fixed multiplicity one, not just finite toy examples. This is model-level nonreconstruction; it is not itself a second independent open pillar.
