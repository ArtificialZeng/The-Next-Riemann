# Higher algebraic K-theory: all-degree isogeny distortion and moving-prime precision

## 1. Exact comparison over finite fields

Let E,E' be elliptic curves over F_q and φ:E→E' an isogeny. Fix ℓ≠char F_q and a=v_ℓ(deg φ). For all extension degrees r≥1 and higher even degrees 2j≥2, let A and A' be the ℓ-primary subgroups of K_{2j}(E/F_{q^r}) and K_{2j}(E'/F_{q^r}), respectively. By the classical calculation of smooth projective curve K-groups ([Weibel, K-book VI §6, Thm 6.7](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.VI.pdf)), the odd groups are two copies of K_{odd}(F_{q^r}), and the positive even ℓ-primary group is the invariants of the geometric Jacobian's ℓ-power torsion twisted by j. Equivalently
$$
A=L/ML,\quad L=T_ℓE,\quad M=q^{rj}F^r-I,
$$
where F is arithmetic Frobenius on the Tate module. Indeed invariants of L⊗Q_ℓ/Z_ℓ under M are isomorphic to the cokernel on L: M invertible rationally (F eigenvalues absolute value √q), so map a kernel representative v to Mv mod ML. The same holds for L'=T_ℓE'. The isogeny identifies L as a Frobenius-stable sublattice of L' of index ℓ^a (the prime-to-characteristic kernel degree calculation).

Apply the snake lemma to multiplication by M on 0→L→L'→C→0, |C|=ℓ^a. Since the first two vertical maps are injective,
$$
0\to\ker(M|C)\to A\to A'\to\operatorname{coker}(M|C)\to0.
$$
The outer finite groups have equal order ℓ^b, b≤a. In particular |A|=|A'|; let D be their common image. Sort their Smith exponents in decreasing order, padding by zeros. If H is a quotient of G, the induced maps on ℓ^{k−1}G/ℓ^kG show that the number of exponents ≥k cannot increase; subgroups give the same conclusion by dualizing. Thus all coordinates of the exponent vector λ(D) are bounded by the corresponding coordinates of λ(A),λ(A'). Their total differences from λ(D) equal b≤a. Consequently
$$
\boxed{\ \|λ(A)-λ(A')\|_\infty\le a,\qquad
\|λ(A)-λ(A')\|_1\le2a.\ }
\tag{1}
$$
This is a uniform higher-degree and field-extension comparison, without a spectral-gap assumption on an integral Frobenius lattice. Both inequalities are sharp at *every* r,j in the following fixed degree-two actual example. No 2025–2026 result is used in the proof.

## 2. A simultaneous all-extension, all-even-degree formula

Over F₅ take E₁:y²=x³+x, E₂:y²=x³+x+2. Their rational point number is four, with 2-torsion ranks two and one respectively: E₁(F₅)=(Z/2)², E₂(F₅)=Z/4. Both have Frobenius polynomial T²−2T+5. They are explicitly 2-isogenous: translate x=u+2 in E₁ to y²=u³+u²+3u. The quotient by (0,0) sends y²=u³+au²+bu to y²=v³−2av²+(a²−4b)v, via v=u+a+b/u, y'=y(1−b/u²) up to sign; substitution verifies the equation, and v has generic degree two in u. With a=1,b=3 gives y'²=v³+3v²+4v over F₅, translation v=s−1 gives y'²=s³+s−2; scale x,y by 2²,2³ to obtain E₂. Thus the rational Chow motives (using the usual point/degree decomposition and inverse dual isogeny on h¹), rational compatible Frobenius realizations, and zeta functions over every finite constant extension agree.

Write F_i=I+A_i on T₂E_i. Cayley–Hamilton gives A_i²=−4I. For E₁ the whole 2-torsion is rational, so A₁=2B, B²=−I. Reduction of B modulo 2 is nonscalar: scalar would have to be I, implying (B−I)²=−2B divisible by four, impossible. For E₂ A₂ mod 2 is a nonzero nilpotent and hence nonscalar, from rational 2-torsion rank one and A₂²=−4I.

Let integers a_r,b_r be determined by (1+2i)^r=a_r+2ib_r. Then F_i^r=a_r I+b_r A_i. Put h=v₂(r). For odd r, a_r≡1 mod4 and b_r odd by binomial expansion. In every r, v₂(b_r)=h using b_{2r}=2a_rb_r and odd a_r. For even r, v₂(a_r−1)=h+1: from
$$
a_{2r}-1=(a_r-1)(a_r+1)-4b_r^2
$$
the first term for odd r has valuation ≥3 and the second exactly2. Inductively when a_r−1 has valuation h+1≥2, a_r+1 has valuation1 and the terms have distinct valuations h+2 and 2h+2. This proves the formula under doubling.

Set u=5^{rj}a_r−1, v=5^{rj}b_r. The binomial/doubling identity for 5 gives v₂(5^{rj}−1)≥h+2. Hence v₂(u)≥2 for odd r and exactly h+1 for even r; v₂(v)=h. The determinant of uI+vA_i is u²+4v². For odd r its valuation is2; for even r both u and 2v have valuation h+1, their squared odd factors sum to 2 mod8, giving valuation 2h+3. By nonscalarity modulo 2, the smallest Smith exponent is min(v₂(u),v₂(2v)) for E₁ (after dividing by the smaller power a nonzero matrix mod2 remains even in the tied case), and min(v₂(u),v₂(v)) for E₂. The second exponent follows from the determinant. Thus for **every** r,j≥1:
$$
\begin{array}{c|c|c}
& K_{2j}(E_{1,r})\{2\}& K_{2j}(E_{2,r})\{2\}\\
r\text{ odd}&(\mathbb Z/2)^2&\mathbb Z/4\\
r\text{ even}&\mathbb Z/2^{h+1}\oplus\mathbb Z/2^{h+2}&\mathbb Z/2^h\oplus\mathbb Z/2^{h+3}.
\end{array}
\tag{2}
$$
All odd-degree groups coincide by the same classical curve theorem; all other prime parts of even groups coincide (isogeny is prime-to-ℓ there, positive higher K groups prime-to-5). K₀=Z⊕Pic also distinguishes torsion at base degree. Formula (2) proves sharpness of both bounds (1) uniformly with a=1.

**Priority distinction:** the specific pair and several K₂ and higher computations and 2-power extension tables already occur in [Ji–Qin 1112.5920](https://arxiv.org/pdf/1112.5920), Table II. The result retained is the uniform formula for arbitrary r,j and sharp quantitative isogeny comparison and precision amplification, not discovery of the elliptic curves or the base K-group calculation. Independent priority review on the uniform refinement remains necessary.

## 3. Exact moving-precision blind window and dimension amplification

For K-theory with Z/2^k coefficients, multiplication by 2^k on the spectrum gives
$$
0\to K_n/2^k\to K_n(;\mathbb Z/2^k)\to K_{n-1}[2^k]\to0.
$$
Thus for n=2j and n=2j+1, j≥1, the ratio of the group orders for E₁ and E₂ is exactly
$$
\begin{cases}
2,& r\text{ odd},\ k=1,\\
2,& r\text{ even},\ k=h+1\text{ or }h+2,\\
1,&\text{otherwise}.
\end{cases}
$$
Indeed the log₂ order of the truncation of a Smith vector is Σ min(k,λ_i), and the adjacent odd groups cancel. No assertion is made that all finite-coefficient group structures or operations coincide whenever orders coincide. In the indicated two-window range the orders genuinely distinguish the curves, whereas a prescribed bounded coefficient-order precision eventually loses the signal as h grows.

For X_i=E_i×P^s, the projective bundle formula repeats K_n(E_i) s+1 times. The same degree-two finite étale morphism persists, as do equality of rational motives and zeta functions. Hence the ℓ¹ Smith distortion is 2(s+1), and the order ratio in the critical window is 2^{s+1}. There can be no bound on total Smith distortion depending **only** on the degree of a finite morphism independent of motivic multiplicity/dimension. The norm in (1) precisely pertains to elliptic curves (rank-two Tate lattice), not arbitrary varieties.

## 4. Global/local obstruction and exact gate scope

Derived finite coefficient reductions cannot see rational Eilenberg–Mac Lane spectra: H(Q)⊗^L Z/m=0 for every m, and derived ℓ-completions vanish since every ℓ-power multiplication is invertible; nevertheless π₀=Q. Even adding rational vanishing cannot imply global finite generation: for A=⊕_{ℓ prime} Z/ℓ, A⊗Q=0, each derived ℓ-adic completion has homotopy equal to Z/ℓ in degree zero and zero elsewhere, and H(A)⊗^L Z/m has finite π₀,π₁. To see the completion assertion decompose A into its ℓ-component and the rest; multiplication by ℓ is iso on the rest, whereas derived completion of the bounded ℓ-torsion finite component is itself (the transition maps on the degree-one Tor of reductions are eventually zero). Yet A is not finitely generated. These are derived abelian countermodels, not claimed K-groups of schemes.

They explain why any general finite-prime local comparison would require separate control of rational invisibility and infinitely many prime components. The classical Kahn framework already gives substantial implications among Bass, Parshin and rational Beilinson–Soulé; merely stacking those vanishing conditions is not an independent architecture. See five-gate audit. Equations (1)–(2) and their finite-coefficient window are native K-theory theorems on explicit varieties, not a proof of the major conjectures.

## 5. Smooth proper mixed-characteristic lift with uniform all-degree torsion discrepancy

The preceding finite-field model admits a complementary genuinely arithmetic-family version. Over Z[1/2] take
$$
\mathcal E:y²=x(x²+2x+2),\qquad
\mathcal E':y²=x(x²−4x−4).
$$
Their Weierstrass discriminants are −256 and 8192 by 16b²(a²−4b), so both pointed projective curves are smooth proper at every odd prime. The explicit degree-two isogeny with coefficients a=b=2 is
$$
x'=x+2+2/x,\qquad y'=y(1−2/x²).
$$
Substitution verifies the new cubic, and x solves the quadratic x²+(a−x')x+b=0, with y then recovered away from finitely many points. The pointed morphism of elliptic curves has separable degree two over Q and each odd prime (the standard 2-isogeny); it commutes with Frobenius. Thus in every odd-prime fiber and over Q the rational Chow motives agree, by the dual-isogeny rational inverse on h¹.

Over F₅ both have 8 rational points, with three versus one nonzero rational 2-torsion points. Thus groups Z/4⊕Z/2 versus Z/8, and Frobenius polynomial T²+2T+5. The trace is now negative of the earlier example's. Put −F=I+A: still A²=−4I, with A/2 nonscalar modulo2 for the full rational 2-torsion curve and A mod2 nonscalar for the second. The earlier Gaussian recurrence applies. This time set u=(−1)^r5^{rj}a_r−1, v=(−1)^r5^{rj}b_r. When r is even, the calculation (2) is unchanged. When r is odd, a_r≡1 mod4 and 5^{rj}≡1 mod4 give v₂(u)=1, v₂(v)=0. Therefore v₂(u²+4v²)=3, since the two odd squares after division by4 sum to2 mod8. The minimum Smith exponents are 1 and 0 respectively, yielding, for every r,j≥1, h=v₂(r):
$$
\begin{array}{c|c|c}
&K_{2j}(\mathcal E_{5^r})\{2\}&K_{2j}(\mathcal E'_{5^r})\{2\}\\
r\text{ odd}&\mathbb Z/2\oplus\mathbb Z/4&\mathbb Z/8\\
r\text{ even}&\mathbb Z/2^{h+1}\oplus\mathbb Z/2^{h+2}&\mathbb Z/2^h\oplus\mathbb Z/2^{h+3}.
\end{array}
$$
So the same sharp distortion (1) holds at the actual smooth proper fiber over 5 of arithmetic families which are rational-motivically indistinguishable in *every* corresponding odd-prime fiber. The coefficient-order ratio is 2 at k=1,2 for odd r and the previous h+1,h+2 window for even r. This is an integral positive-degree obstruction in a smooth proper mixed-characteristic setting, not a purported counterexample to Bass finite generation or Parshin.

For another elementary arithmetic-support boundary, put U_p=Spec Z[1/p] for a prime p. All generic fibers are Spec Q, and Quillen localization plus finiteness of the finite-field K-groups gives rational isomorphism K_i(Z)_Q→K_i(U_p)_Q for i≥2. Integrally K₂(F_p)=0 and K₁(Z)→K₁(Z[1/p]) is injective; hence the same exact sequence gives 0→Z/2→K₂(U_p)→F_p^×→0 (classical K₂(Z)=Z/2). Thus torsion quotient order/exponent is unbounded while the generic fiber and rational groups agree. Arbitrarily high 2-power quotients occur: any odd prime divisor of 2^{2^m}+1 has ord_p(2)=2^{m+1}. The individual groups are still finite. This test makes explicit why varying arithmetic support cannot be erased in a global finiteness estimate.
