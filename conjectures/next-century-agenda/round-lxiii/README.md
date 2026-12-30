# Round LXIII — Complete kernel bridge from PolyUFZTF to Schinzel H

- Author: Zijian Zeng
- Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
- ORCID: 0000-0002-6038-5155
- Email: ShawnZengAI@outlook.com

**Outcome A: full all-degree conditional implication formalized.** All five Lean modules frozen at baseline a80f28fd06f433337b414eb3e0800d59c8fb0388 remain byte-identical. The new [PolyUFZTFToSchinzelH.lean](../../../lean4_challenge/NextRiemannChallenge/PolyUFZTFToSchinzelH.lean) proves unconditional fixed-polynomial proper-power deletion and the exact literal theorem:

    theorem polyUFZTF_implies_schinzelH (h : PolyUFZTF) : SchinzelH

It establishes the stronger all-block count for every admissible finite family, without a degree, monicity, height, or length bound on the fixed family. Neither PolyUFZTF nor Schinzel H is asserted without a hypothesis. This is a semantic bridge, not a proof of either conjecture. The argument has classical determinant-method antecedents; Round XV already proved the classical implication by a different, stronger moving-height deletion route. See [firewall.md](firewall.md).

## 1. Counterexample-first audit and proof redesign

The deletion assertion counts *preimages of proper prime powers* of positive values of a fixed irreducible nonconstant integer polynomial. Merely counting all squares up to order X^d does not give a saving when d≥2. Absolute-value growth is insufficient if values repeat; high-exponent counting must establish eventual injectivity. Positive leading coefficient gives eventual positivity and strict monotonicity, not positivity at every input.

The LXII paper argument used a Vandermonde determinant and derivatives of order floor(d/j)+1. Directly porting a compact determinant identity, or assuming that a real approximating polynomial has rational coefficients, would create unnecessary formalization hazards. The checked proof instead uses rational Lagrange interpolation with an explicit integer common denominator, and the slightly larger derivative order r=d+1. This weaker exponent still gives a genuine fixed-family saving. Neither numerical roots nor an external integral-points theorem is used.

Adverse cases:
- d=1: low exponents [2,d] are empty; high-exponent counting suffices.
- d=2: the general fixed-exponent argument covers squares without relying on the special exclusion for n²+1. Landau's deletion is also recovered from the general theorem.
- Nonmonic P: positive-degree irreducibility over ℤ implies primitivity; native Gauss's lemma transfers irreducibility to ℚ[X]. The leading coefficient is not assumed a unit.
- P may have negative or zero values at small natural inputs. The proof works beyond eventual positivity, compares natAbs with signed evaluation, and then converts to the frozen Int.toNat condition.
- Repeated forms and associates: positive-leading associates over ℤ are equal, and deduplication preserves membership and admissibility. The final theorem has no pairwise-nonassociation premise.

The module proves an actual nonmonic cubic 3x³+2: primitive by coefficients 3 and 2, irreducible by Eisenstein at 2, degree exactly 3, leading coefficient 3, and not monic. Admissibility follows from evaluation at 1 modulo 2 and at 0 modulo any other prime. For every rational Q and j≥2, its rational image minus Q^j is nonzero. It also certifies the negative small input of x−2 and derives deletion for that polynomial. These are kernel witnesses, not just examples in prose.

## 2. Analytic approximation, entirely formalized

Write \(P_R\) for P's real coefficient image, with degree d and positive leading coefficient. For a real exponent β≤1 define polynomials
\[
 R_0=1,\qquad R_{k+1}=P_R R_k'+(\beta-k)P_R'R_k.
\]
At each x with \(P_R(x)>0\), the checked identity is
\[
 (P_R^\beta)^{(k)}(x)=P_R(x)^{\beta-k}R_k(x).
\]
The proof is local: positivity persists in a neighborhood, the inductive derivative identities agree there, and real-power differentiation and the product rule apply. Derivative order is a natural variable, not a list of hand-coded formulas. For d≥2, \(\deg R_k\le k(d-1)\), respecting the zero-polynomial natural-degree convention. These statements are proved by kernel induction.

Set r=d+1. For sufficiently large x≥1, leading-coefficient asymptotics give
\[
 P_R(x)\ge c x^d,\qquad P_R(x)\ge1,\qquad |R_r(x)|\le M x^{r(d-1)}
\]
with c,M>0 depending only on P and β. Since β−r≤−d and r(d−1)=d²−1,
\[
 |(P_R^\beta)^{(r)}(x)|\le M/(c^d x).
\]
Every eventual inequality follows from Mathlib's polynomial leading asymptotics and the proved recurrence, not an assumed smoothness or derivative-growth hypothesis.

On every interval [a,a+H] with a≥X sufficiently large and H>0, the derivative bound and native Mathlib Taylor remainder yield a real polynomial q of degree <r with
\[
 |P_R(t)^\beta-q(t)|\le (A/X)H^r\quad (a\le t\le a+H).
\]
The proof constructs the offset Taylor polynomial through order d, then composes it with x−a and verifies degree and exact evaluation. The theorem root_taylor_absolute supplies this approximation. Taking β=1/j, j≥2, gives the approximation of positive integer roots when P(n)=y^j; integer_root_eq_rpow separately checks the cast and power identity.

## 3. Rational lattice interpolation and elimination

Take a finite set S of integer abscissas in a window of width H≥1, with integer ordinates y(s) satisfying P(s)=y(s)^j. Assume a real polynomial q of degree <r has pointwise error ≤ε. If |S|<r, the desired count is immediate. Otherwise choose exactly r anchors A⊆S.

For i∈A let
\[
 d_i=\prod_{k\in A,k\ne i}(i-k),\quad
 b_i(x)=\prod_{k\in A,k\ne i}(x-k),\quad
 D=\prod_{i\in A}d_i.
\]
All d_i are nonzero integers, so |d_i|≥1 and D≠0. The rational Lagrange interpolant is
\[
 Q(x)=\sum_{i\in A} y(i)b_i(x)/d_i.
\]
Mathlib's interpolation theorem reproduces q from its own values at the anchors because deg q<r. There is no rationality assumption on q. At x∈S,
\[
 |Q(x)-y(x)|\le\varepsilon(1+rH^{r-1}),\quad |D|\le H^{r(r-1)}.
\]
The common denominator clears exactly: D(Q(x)−y(x)) is an integer, proved directly via the finite product of denominators and the integer interpolation numerators. Thus whenever
\[
 \varepsilon(1+rH^{r-1})H^{r(r-1)}<1,
\]
that integer is zero, and every sample lies on the **same rational** polynomial Q of degree ≤r−1. This is the determinant-method integrality step in denominator-clearing form; the product over ordered anchor gaps is conservative but avoids assuming a sharper determinant identity.

The primitive Gauss lemma gives irreducibility of P's rational image. For j≥2 it cannot equal the jth power of any rational polynomial, regardless of the leading coefficient. Consequently the nonzero polynomial P_Q−Q^j has degree at most max(d,j(r−1)), and every sample abscissa is a root. Native finite root counting gives
\[
 |S|\le\max(d,j(r-1)).
\]
The theorem short_interval_power_card_le checks all these steps, including insufficient anchors.

## 4. All-block proper-power deletion

For each fixed 2≤j≤d, choose r=d+1, \(N=r+r+r(r-1)=r(r+1)\), \(\alpha=1/(2N)\) and H=floor(X^α). Eventually H≥1 and H≥X^α/2. With ε=AH^r/X, the interpolation threshold is at most
\[
 A(1+r)H^N/X\le A(1+r)X^{-1/2}<1.
\]
The short-window count holds on every such window, independent of anchors or occupancy. Cover [X,2X) by at most floor(X/H)+1 windows. The kernel assigns each n by the exact quotient and remainder of n−X by H and proves the finite cardinality bound, then proves floor(X/H)+1 ≤ 3X^(1−α). Each low exponent contributes at most 3 max(d,jd) X^(1−α) integer preimages, eventually. The Lean theorem returns an existential saving; the explicit α used in its construction is as above. Constants and thresholds depend on the fixed polynomial and exponent.

For j>d, a separate checked argument establishes eventual positive derivative of the real polynomial image, hence injectivity on sufficiently large natural inputs; eventual positivity transfers it to absolute values. It also proves eventual growth |P(n)|≤Cn^d with integer C. On any finite injective set with f(n)<2^E, every prime power representation with exponent at least e₀ and E≤Le₀ has base <2^L and exponent <E. Choosing a witness pair for each input is an injection into a finite rectangle of cardinality 2^L E.

For the block let K=4(d+1), L=4d+1, e=L(d+1), and m=floor(log base 2^K of X). The exact checked inequalities for sufficiently large m are
\[
 f(n)<2^{em},\quad
 \operatorname{highPowerCount}\le2^{Lm}(em)\le2^{(L+1)m}\le X^{1-2/K}.
\]
The conservative starting parameter is m₀=4+C+N+N'+Kd+d+e, where N and N' are the eventual growth and injectivity thresholds. X≥2^(Km₀) suffices. Exponents and constants are exact kernel arithmetic; the existence of N,N' follows from proved polynomial asymptotics and is not a uniform coefficient-independent threshold.

Every nonprime prime power has a witness exponent ≥2. Split at d by finite unions and combine low exponent bounds with the high-exponent rectangle. Finite maxima of the exponents and sums of constants preserve a strict saving. The resulting **unconditional** theorem is:

    theorem polynomial_properPowerCount_saving (P : Polynomial ℤ)
        (hp : Irreducible P) (hd : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
        ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
          (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤
            C*(X:ℝ)^(1-κ)

This returns exactly the requested existential κ,C,B for every fixed polynomial, including d=1. The weaker denominator-clearing estimate suffices; no optimal saving or uniformity for polynomials varying with X is asserted.

## 5. Exact frozen-conjecture bridge

For any fixed finite family take maxima of the individual deletion bounds and a common exponent σ<1. The frozen familyCount_transfer gives total power count ≤ prime count + C X^σ, using the integer floor of the real bound and a finite union count. The frozen powerSaving_count_transfer preserves every near-linear exponent 1−η. Invoke polyUFZTF_powerCount_lower on the deduplicated family, then restore the original membership and identify natAbs with Int.toNat through eventual positivity. Thus:

    theorem polyUFZTF_schinzel_primeCount_lower (h : PolyUFZTF)
        (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
        (η : ℝ) (hη : 0 < η) :
        ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
          (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)):ℝ)

With η=1/2 the count is strictly positive on all sufficiently large blocks. Choosing X≥B₀+1 yields an n>B₀ for any prescribed B₀, with simultaneous actual primes in precisely the frozen SchinzelH predicate. No promise of actual primes is assumed during deletion, and no Diophantine conjecture is imported.

The full tube is used only through the previously checked origin-disk count. This round upgrades the *formal* implication, not the truth of the zero-free hypothesis. No stronger analytic pressure profile, moving-height estimate, or unconditional prime tuple theorem is claimed. The open mathematical target remains PolyUFZTF itself.

## 6. Verification

The new module includes all derivative, Taylor, denominator, root-count, finite-window, high-exponent, family-transfer, edge-case and headline proofs. The full verbatim kernel replay is in [verification.txt](verification.txt).

- New proof module: 1,342 physical lines and 56 named theorems; total audited declarations 247 (52 core + 89 QuantumPCP + 50 PolyUFZTF + 56 all-degree).
- Fresh Linux x86_64 build of the full package using Lean 4.37.1 and Mathlib v4.37.1: 6,879 jobs, zero warnings and zero errors.
- All 247 axiom outputs are subsets of {propext, Classical.choice, Quot.sound}; 13/13 manifest entries pass; all five frozen source hashes match.
