# Polynomial pullback is not governed by ambient nilsequence uniformity

**Status:** unconditional obstruction theorems and an explicit class-field calibration. No proof of polynomial Chowla, Bateman–Horn or a new unified conjecture is claimed. Priority of these elementary syntheses is not asserted.

## 1. An exact elementary mixed counterexample

Define the completely multiplicative function $f:\mathbb N\to\{\pm1\}$ by
$$
f(2)=-1,\qquad
f(p)=
\begin{cases}
-1 & p\equiv3\pmod8,\\
1 & \text{otherwise}
\end{cases}
\quad(p>2).
$$

Then f is aperiodic on every arithmetic progression. Consequently, by the higher-order Fourier theory of Frantzikinakis–Host, its Gowers uniformity norms of all fixed orders at least two tend to zero; its correlations with each fixed polynomial nilsequence vanish. Nevertheless,
$$
f(n^2+1)=(-1)^n \quad(n\ge1).
$$
Thus the unweighted pullback average tends to zero, while its correlation with the fixed one-step nilsequence $e(n/2)$ is exactly one at every averaging length. Changing only f(2) to +1 instead gives $f(n^2+1)=1$ identically.

**Proof of the exact pullbacks.** Every odd prime divisor of $n^2+1$ is 1 mod 4, since -1 is a quadratic residue. Such primes have f-value one. The valuation at two is zero if n is even, exactly one if n is odd. Complete multiplicativity gives the formula.

**Proof of aperiodicity.** For every Dirichlet character χ of fixed modulus and every real t, the pretentious squared distance
$$
\sum_{p\le X}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p}
$$
tends to infinity. At t=0, compare on the residue classes modulo the least common multiple of the modulus of χ and 8. The sign function on $(\mathbb Z/8)^\times$ is not a character: it has value -1 at 3 and +1 at both 5 and 7, whereas 3·5=7 mod 8. It cannot equal a Dirichlet character on every good residue class, and the harmonic prime sum on any mismatched class diverges. At t≠0 the prime number theorem in arithmetic progressions and partial summation bound the signed twisted sum by a constant depending on χ,t. To see the boundedness, each main term is a constant multiple of $\int_2^X u^{-1-it}/\log u\,du$, which converges by integration by parts; the fixed-modulus PNT error is integrable after partial summation. The harmonic prime sum therefore gives the divergence.

Halász's mean-value theorem (equivalently its qualitative vanishing criterion for bounded multiplicative functions) gives zero mean for fχ for every fixed χ. Character orthogonality gives aperiodicity on coprime progressions; on noncoprime progressions divide out the gcd with the modulus and use complete multiplicativity. Apply Frantzikinakis–Host, [Higher order Fourier analysis of multiplicative functions and applications](https://arxiv.org/abs/1403.0945), JAMS 30 (2017), 67–157, Theorem 2.4 (aperiodicity iff all-order uniformity). The standard nilsequence/Gowers duality yields the fixed-nilsequence correlation assertion.

This example is not a counterexample to polynomial Chowla for the actual Liouville function. It refutes the stronger abstract transfer from ambient aperiodicity plus unweighted polynomial cancellation to arbitrary nilsequence-marked cancellation. The visible mod-2 mark explains why finite valuation masks must be retained.

## 2. Every irreducible nonlinear polynomial admits a completely multiplicative obstruction

**Theorem.** For every fixed irreducible $P\in\mathbb Z[x]$ of degree at least two, there is a completely multiplicative $f:\mathbb N\to\{\pm1\}$, aperiodic on all arithmetic progressions and hence uniform in every fixed Gowers order, with
$$
f(|P(n)|)=1
$$
for every integer n for which P(n) is nonzero.

**Proof.** Let L be the splitting field, and G its Galois group acting transitively on the roots of P. The average number of fixed roots of a group element is one by orbit counting. The identity fixes more than one, hence there is a derangement conjugacy class C. For primes away from the finite bad set consisting of primes dividing the leading coefficient, discriminant or ramification, the Frobenius root-count criterion says that every prime with Frobenius in C has no root of P modulo that prime.

Choose an auxiliary rational prime ℓ≥5 unramified in L. Define f(p)=-1 exactly at good primes with Frobenius in C and p=1 mod ℓ, and +1 elsewhere, extending completely multiplicatively. A prime of sign -1 never divides a nonzero polynomial value, proving the exact assertion.

For aperiodicity, fix χ of modulus m and a real t. In the finite Galois compositum of L and the cyclotomic field of modulus lcm(m,ℓ), all signs and χ-values outside finitely many primes are class functions of Frobenius. For t≠0, fixed-field Chebotarev PNT and partial summation bound the twisted prime sum as in Section 1. For t=0 it suffices to find a nonempty joint conjugacy class where the sign differs from χ.

Write the common modulus as $\ell^a m_0$ with ℓ not dividing m₀. The compositum $L\mathbb Q(\zeta_{m_0})$ is unramified at ℓ. The extension $\mathbb Q(\zeta_{\ell^a})/\mathbb Q$ is totally ramified there, so their intersection is trivial. Both are Galois, hence they are linearly disjoint. Fix a joint element in the first factor whose restriction to L belongs to C, and vary the entire $\ell^a$-cyclotomic component. The sign pattern on this component is negative on the residue class 1 mod ℓ and positive on all other reduced classes. A Dirichlet character restricted to this component, multiplied by a fixed scalar from the other component, cannot equal this sign function: a nonconstant character up to a scalar taking only the values ±1 must take each equally often, whereas the negative fraction is $1/(\ell-1)$, strictly between zero and one half. Thus there is at least one mismatched joint conjugacy class, of positive prime density. The pretentious distance diverges by the fixed-field Chebotarev theorem, and the Halász–Frantzikinakis–Host argument applies as before.

The same construction works for a finite polynomial tuple if its joint Galois representation admits a common derangement (an element fixing no root of any polynomial in the tuple). That hypothesis cannot be omitted from this construction.

## 3. A non-Abelian obstruction even to root-weighted rational aperiodicity

One might attempt to repair Section 2 by measuring pretentiousness only on primes accessible to the polynomial. Define
$$
\rho_P(p)=\#\{a\bmod p:P(a)=0\bmod p\}.
$$
The following unconditional example shows that even this corrected rational pretentiousness test is insufficient. Here the bias is caused by an unramified ideal class character, not by using only inaccessible primes.

**Theorem.** There exists an explicit primitive, admissible, positive irreducible polynomial P of degree eight, and a completely multiplicative sign f, such that

1. $f(P(n))=1$ for every integer n;
2. f is aperiodic and ambient Gowers uniform in every fixed order;
3. for every fixed rational Dirichlet character χ and every fixed real t,
$$
\sum_{p\le X}\frac{\rho_P(p)}p
(1-\Re(f(p)\overline{\chi(p)}p^{-it}))
=\log\log X+O_{\chi,t}(1).
$$

Thus even maximal divergence in this root-count-weighted rational test does not force any unweighted polynomial-value cancellation.

### 3.1 Explicit field and polynomial

Let $F=\mathbb Q(\sqrt{-30})$, with discriminant -120. Its class group has order four: the reduced positive binary quadratic forms of this discriminant are
$$
[1,0,30],\ [2,0,15],\ [3,0,10],\ [5,0,6].
$$
The discriminant factors as the three prime discriminants $8,-3,5$. Genus theory gives a genus group of order four, so the first Hilbert 2-class field is the genus field
$$
K=\mathbb Q(\sqrt2,\sqrt{-3},\sqrt5).
$$
It is Galois over Q, of degree eight.

We use the classical class-field computation of Kisilevsky, cited explicitly on p. 52 of F. Lemmermeyer, [Unramified quaternion extensions of quadratic number fields](https://www.numdam.org/item/JTNB_1997__9_1_51_0.pdf), J. Théorie des Nombres Bordeaux 9 (1997), 51–68: the second Hilbert 2-class field H of this F has Galois group Q₈ over F. This is an established example, not a new existence conjecture. Since the Hilbert class tower is invariant under automorphisms of its base, H is Galois over Q. Its first layer K is the fixed field of the center of Q₈. Thus H/K is unramified quadratic and its nontrivial automorphism z lies in the commutator subgroup of Gal(H/Q). The element z is central in Gal(H/Q) because its order-two subgroup is characteristic in the normal quaternion subgroup.

Set $\theta=\sqrt2+\sqrt{-3}+\sqrt5$. Its eight sign-conjugates are distinct by the linear independence of the corresponding radical basis elements, so it is primitive. Its minimal polynomial is
$$
m_\theta(T)=T^8-16T^6+184T^4+960T^2+3600.
$$
This follows by multiplication over the eight sign choices; its discriminant is $2^{76}3^{10}5^{10}$, as obtained by the resultant with its derivative. Both identities may also be checked by successive differences of squares. Choose
$$
P(n)=N_{K/\mathbb Q}(1+30\theta n)
=1-16(30n)^2+184(30n)^4+960(30n)^6+3600(30n)^8.
$$
The polynomial is irreducible over Q by taking the reciprocal and rescaling the minimal polynomial. It is primitive and admissible because P(0)=1. Every factor in its norm product occurs in a complex-conjugate pair and each embedding of θ has nonzero imaginary part; therefore P is positive on the real axis. No polynomial value is divisible by 2,3 or 5. All primes of ramification of H/Q divide 30, since H/F is unramified and disc F=-120.

### 3.2 Class character and exact pullback

For a good prime p, let f(p)=-1 if its Frobenius in H/Q equals z and f(p)=+1 otherwise. Set f(2)=f(3)=f(5)=1 and extend completely multiplicatively.

If p divides P(n), then p is good and the minimal polynomial of θ has a root modulo p (take the inverse of -30n modulo p). Since K/Q is Galois and unramified at p and p is outside the index of the order generated by θ, this is equivalent to p splitting completely in K. Its Frobenius in H/Q must be either 1 or z. Every prime ideal of K over p has residue degree one and the same Frobenius in H/K since z is central. Let ψ be the quadratic ideal class character corresponding to the unramified extension H/K. At each prime of K over p we therefore have
$$
\psi(\mathfrak p)=f(p).
$$

Factor the integral principal ideal $(1+30\theta n)$ into prime ideals. The residue degree one statement and complete multiplicativity show
$$
f(P(n))=\psi((1+30\theta n))=1.
$$
The last equality is the defining property of the unramified ideal class character; K is totally imaginary, so there is no real-place or narrow-class correction. In contrast with Section 2, the -1 primes here are *accessible*: they split completely in K and P has eight roots at each such prime.

### 3.3 Weighted rational pretentiousness calculation

Fix a Dirichlet character χ of modulus m. In the compositum $H\mathbb Q(\zeta_m)$, the intersection $H\cap\mathbb Q(\zeta_m)$ is Abelian over Q, so every commutator in Gal(H/Q) fixes it. In particular z is trivial on the intersection. The joint Galois group thus contains the central element (z,1). Multiplication by this central involution pairs every joint Frobenius class with H-coordinate 1 with the one of H-coordinate z, preserving its size and cyclotomic component. Both classes have the same Dirichlet value and opposite f-sign.

For all good primes, $\rho_P(p)$ is eight if the H-coordinate is 1 or z and zero otherwise. The Chebotarev weighted average of $\rho_P f\overline\chi$ over the joint group is consequently zero, by the explicit pairing. The fixed-field Chebotarev PNT gives
$$
\sum_{p\le X}\frac{\rho_P(p)f(p)\overline{\chi(p)}p^{-it}}p=O_{\chi,t}(1)
$$
by partial summation, for every fixed real t, including t=0. Here the constant may depend on the fixed finite field and on t; no uniformity over growing conductors or frequencies is asserted.

Also, the splitting probability in K is 1/8, so the fixed-field Chebotarev harmonic-prime asymptotic yields
$$
\sum_{p\le X}\frac{\rho_P(p)}p=\log\log X+O(1).
$$
Subtracting real parts proves the claimed exact leading weighted-distance asymptotic.

Unweighted pretentious-distance divergence follows immediately from $\rho_P(p)\le8$ and the nonnegativity of each summand. As above, Halász and Frantzikinakis–Host give all-order ambient uniformity and fixed nilsequence orthogonality. This completed example shows that correcting the inaccessible-prime defect by root counts still misses non-Abelian class-group information.

## 4. Consequences for a possible marked correlation architecture

These examples establish three distinct obstructions:

* Ambient multiplicative uniformity is blind to nonlinear polynomial pullback, for **every** fixed irreducible nonlinear polynomial.
* Even knowing unweighted pullback cancellation does not guarantee nilsequence-marked cancellation: Section 1 gives an exact periodic mark, so local valuation information is necessary.
* Correcting both by weighting pretentiousness on polynomial-accessible primes and testing all rational Dirichlet characters still misses unramified ideal class characters. Section 3 gives an explicit degree-eight obstruction with positive-density accessible -1 primes and a sharp weighted distance asymptotic.

The third example suggests that a meaningful general multiplicative polynomial correlation criterion would need to retain class-field data in the polynomial's splitting or root field, up to appropriate ideal-norm compatibility. It does not identify a sufficient criterion. Merely requiring rational nonpretentiousness, even with Galois root-count weights, is provably false. Restricting to Liouville or von Mangoldt, which have their own fixed prime values, avoids these particular counterexamples; no claims about those actual functions are refuted here.

## 5. Primary literature firewall (including 2025–26)

* N. Frantzikinakis and B. Host, [Higher order Fourier analysis of multiplicative functions and applications](https://arxiv.org/abs/1403.0945), JAMS 30 (2017), 67–157: aperiodicity/all-order uniformity equivalence; its positive two-variable polynomial applications are not arbitrary one-variable polynomial pullbacks.
* B. Green and T. Tao, [The Möbius function is strongly orthogonal to nilsequences](https://annals.math.princeton.edu/2012/175-2/p03), Annals 175 (2012): ambient Möbius orthogonality, not general polynomial-value Chowla.
* J. Teräväinen, [On the Liouville function at polynomial arguments](https://arxiv.org/abs/2010.07924): known special cases and almost-all-polynomial results, not full fixed-polynomial cancellation.
* L. Matthiesen, J. Teräväinen and M. Wang, [Quantitative asymptotics for polynomial patterns in the primes](https://doi.org/10.1112/mtk.70103), Mathematika (2026), [arXiv:2405.12190](https://arxiv.org/abs/2405.12190): averaged two-variable polynomial patterns with quantitative generalized von Neumann input. The November 2026 correction fixes edge cases in Theorem 1.3(2) and Corollary 1.4; their scope does not include arbitrary fixed nonlinear univariate polynomial prime asymptotics.
* [Higher uniformity of arithmetic functions in short intervals II: Almost all intervals](https://doi.org/10.1007/s00222-026-01408-6), Inventiones 244 (2026), 967–1091: powerful arithmetic uniformity in short intervals, not a blanket nonlinear pullback transfer.
* W. Banks and K. Ford, [Sets of Integers Satisfying Bateman–Horn Statistics](https://doi.org/10.1093/qmath/haag052), QJM, December 22, 2026: random replacement sets enjoying Bateman–Horn statistics, not a proof for primes.
* F. Lemmermeyer, [Unramified quaternion extensions of quadratic number fields](https://www.numdam.org/item/JTNB_1997__9_1_51_0.pdf), JTNB 9 (1997), 51–68, p. 52: the established Q₈ tower of $\mathbb Q(\sqrt{-30})$ used above.

The obstruction theorems do not require any unverified 2026 research announcement.

## 6. The ideal-theoretic test detects the hidden structure

The rational test in Section 3 fails, but a natural ideal-valued test does not. Lift f to integral ideals of K by
$$
f_K(\mathfrak a)=f(N_{K/\mathbb Q}\mathfrak a).
$$
For prime ideals of residue degree one over an unramified rational prime, the rational prime splits completely in K (K/Q is Galois), so $f_K(\mathfrak p)=\psi(\mathfrak p)$. Every other good prime has residue degree at least two, and
$$
\sum_{\mathfrak p:\ [\kappa(\mathfrak p):\mathbb F_p]\ge2}\frac1{N\mathfrak p}
\le [K:\mathbb Q]\sum_p p^{-2}<\infty.
$$
The finitely many bad primes are harmless. Thus the ideal pretentious distance satisfies
$$
\sum_{\mathfrak p}\frac{1-\Re(f_K(\mathfrak p)\overline{\psi(\mathfrak p)})}{N\mathfrak p}<\infty.
$$
The same example which is maximally nonpretentious on rational accessible primes is therefore pretentious to a nontrivial ideal class character after norm-lifting. This is a genuine distinction between rational character tests and arithmetic-geometric class-field tests, and provides a precise mechanism a corrected theory must at minimum detect. It is not a sufficient-condition conjecture.
