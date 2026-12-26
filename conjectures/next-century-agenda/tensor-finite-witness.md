# The Effective Finite-Witness Law for Asymptotic Tensor Transformations

**Proposed 26 December 2026. Original formulation candidate; screening grade S*, not certified, not a solved conjecture.** The proposed question has a classical mathematical object and a precisely defined approximation task. It is deliberately stronger than asking for another numerical tensor exponent. No claim of historical priority until the literature and arguments have been independently reviewed.

[Next-century agenda](README.md) · [Selection audit](selection-audit.md) · [Supporting checks](verify.py)

## 1. The question: are infinite resource transformations finitely knowable?

Single-copy tensor rank and restriction are finite polynomial existence questions. Asymptotic rank and optimal conversion, however, require arbitrarily many copies. Does there exist one effective, **field-independent** finite bound on how much of this infinite process one has to inspect, once input dimensions and the desired precision are fixed?

Let K be any algebraically closed field, including characteristic zero and all positive characteristics. Fix the order k≥2 and two format vectors d and e in positive integers (they need not be equal). For nonzero tensors S∈⊗_{i=1}^k K^{d_i}, T∈⊗_{i=1}^k K^{e_i}, write U≽_K V when a product of k local linear maps takes U exactly to V. Write ⟨a⟩=Σ_{i=1}^a e_i^{⊗k} for the unit diagonal tensor. Powers are grouped Kronecker tensor powers. Define

$$
a_n^K(S,T)=\min\{a\in\mathbb N_{\ge1}:\langle a\rangle\boxtimes S^{\boxtimes n}\succeq_K T^{\boxtimes n}\},\qquad
b_K(S,T)=\inf_{n\ge1}\frac{\log_2 a_n^K(S,T)}{n}.
$$

This is the logarithmic asymptotic overhead of supplying diagonal tensor resource to a conversion. All a_n are finite: a nonzero S restricts to the scalar unit, and R(T^{⊗n}) copies of the scalar diagonal suffice to generate the target. If B is the product of the e_i (a coarse rank bound), then 1≤a_n≤B^n. Tensoring two witnesses proves a_{n+m}≤a_na_m, so the infimum agrees with the limit by Fekete.

> **Conjecture (effective finite-witness law, EFW).** There is a Turing-computable function N(k,d,e,ε) on positive rational ε such that for every algebraically closed field K and all nonzero S,T of the prescribed formats,
>
> $$
> 0\le \min_{1\le n\le N(k,d,e,\varepsilon)}
> \frac{\log_2 a_n^K(S,T)}{n}-b_K(S,T)\le\varepsilon.
> $$
>
> The modulus is independent of the field, its characteristic, and the coefficients of S and T. No polynomial-time requirement is imposed.

The non-effective version drops “Turing-computable” and is already significant. The conjecture demands the effective version, not merely the existence of an unspecified bound in one fixed field.

## 2. Three avatars of the same missing principle

The following equivalences are unconditional reductions. They do not prove EFW.

For brevity write f_n=log₂(a_n)/n, m_N=min_{n≤N}f_n, b=inf f_n. All values lie in the bounded interval [0,log₂ B]. For each fixed n and integer a, the relation a_n≤a consists of polynomial equations in the entries of finitely many local maps. It is existential first-order definable uniformly in the language of rings. This also proves invariance under extension between algebraically closed fields, by quantifier elimination/existential closedness.

**Theorem A (compactness equivalence).** For fixed formats the following are equivalent:

1. For every ε>0 there is some finite N with m_N−b≤ε uniformly over all algebraically closed fields and all pairs.
2. For every sequence of algebraically closed fields K_j, nonzero pairs S_j,T_j and nonprincipal ultrafilter U, the natural fixed-format tensors over the ultraproduct field K_U satisfy
   $$
   b_{K_U}(S_U,T_U)=\lim_U b_{K_j}(S_j,T_j).
   $$
3. For each rational r and rational δ>0 there is a first-order ring formula Φ_{r,δ}(S,T), uniform over algebraically closed fields, with
   $$b\le r\ \Longrightarrow\ \Phi_{r,\delta}\ \Longrightarrow\ b\le r+\delta.$$

*Proof (1⇒2).* For each fixed n the finite-valued integer a_n commutes with ultraproducts by Łoś's theorem (there are only B^n possible integer costs). Hence so do each f_n and each finite minimum m_N. Without any conjecture, b_{K_U}≥lim_U b_j, because the pointwise inequality f_n≥b holds for all n. Under (1), choose N uniform to within ε. Then b_{K_U}≤m_{N,K_U}=lim_U m_{N,j}≤lim_U b_j+ε. Let ε→0.

*(2⇒1).* If uniformity fails, for some ε>0 and every j choose a field/pair with m_j>b_j+ε. For fixed n the inequalities f_n>b_j+ε hold whenever j≥n; ultraproduct limits give f_{n,K_U}≥lim_U b_j+ε for every n. Taking the infimum contradicts (2). This identifies a **strict exchange-of-limits barrier**, not simply gaps in finite computation.

*(1⇒3).* Choose N for δ/2 and let Φ say m_N≤r+δ/2. Express it as a finite disjunction of polynomial existential tests with integer cutoffs ⌊2^{n(r+δ/2)}⌋. These cutoffs are effectively computable for rational thresholds. Then both inclusions follow.

*(3⇒1).* For a fixed rational r and δ, Φ implies b≤r+δ, hence for all models/pairs satisfying Φ there is some n with f_n≤r+2δ. This infinite cover by first-order formulas has a finite subcover by the logical compactness theorem, on the class of algebraically closed fields and nonzero pairs. Choose a finite rational grid of r values covering [0,log₂ B] with spacing at most δ, and take the largest of the finite witness bounds for the grid. Since each pair lies below the next grid value, m_N−b≤3δ. This proves arbitrary uniform precision.

**Effective refinement.** In (3), if an algorithm constructs Φ from formats and rational r,δ, then EFW follows effectively. Enumerate N until the first-order implication Φ⇒∨_{n≤N}(f_n≤r+2δ) is valid over algebraically closed fields; this validity is decidable by effective quantifier elimination for algebraically closed fields (all characteristics, using the ring language). Compactness ensures termination. The converse is immediate from the explicit finite disjunction. Thus the effective law is equivalent to **effective approximate definability** of the stabilized conversion cost, not merely indefinite enumeration of upper bounds.

These avatars link tensor resource geometry, model-theoretic limits and finite proof/algorithmic certificates. In particular, a semialgebraic argument confined to one characteristic cannot automatically settle the assertion.

## 3. Conditional avalanche

### B. Arithmetic complexity

With S=⟨1⟩, a_n=R_K(T^{⊗n}), so b_K=log₂ of asymptotic tensor rank. EFW supplies a uniform algorithm computing rigorous intervals for that number, by bounded finitely many tensor-rank decisions. This addresses the rank half of the explicit computability question in [Huanyi Zhou, Asymptotic Spectral Geometry and the Complexity of Tensors, §8.2](https://arxiv.org/abs/2611.38525), not the separate circuit-complexity half. More importantly, it gives a field-independent modulus, rather than merely a coefficient-specific algorithm.

For effective computational claims the coefficients must be encoded in an effectively presented field supporting polynomial-system queries (e.g. algebraic numbers or algebraic elements of finite characteristic; equivalently one can use the appropriate ACF decision procedure with effective coefficients). Arbitrary real numbers are not algorithm inputs. Real-valued computability to error ε does not decide equality at a threshold; the exact asymptotic preorder and polynomial-time approximation are not automatic.

### C. Quantum resource geometry

Let Δ_K be Strassen's asymptotic spectrum, normalized additive/multiplicative monotones for restriction, and let R̃,Q̃ denote asymptotic rank and subrank. Use the classical asymptotic spectral theorem: S asymptotically restricts to T with subexponential diagonal assistance iff φ(S)≥φ(T) for all φ∈Δ_K. It yields the exact identity

$$
2^{b_K(S,T)}=\max\left\{1,\sup_{\phi\in\Delta_K}\frac{\phi(T)}{\phi(S)}\right\}.
$$

Indeed applying each φ to every finite witness gives the lower bound, since φ(S)≥1 for nonzero S. Conversely choose any r strictly above the right-hand side and any large n, choose a=⌈r^n⌉. Every spectral inequality holds for ⟨a⟩⊗S^{⊗n} relative to T^{⊗n}; the asymptotic spectral theorem supplies subexponential overhead h_j on its j-fold powers. Consequently a_{nj}≤a^j h_j and the infimum is at most a^{1/n}. Let n→∞ then r decrease. This is a direct application of the classical theorem, not a discovery of spectral duality; see [Strassen's framework and irreversibility](https://theoryofcomputing.org/articles/v017a002/).

Taking T=⟨r⟩ with integer r>∏d_i gives r / Q̃_K(S) exactly on the right (since Q̃_K=minφ(S)); with S=⟨1⟩ it recovers R̃_K. Thus EFW computes asymptotic subrank as well, by approximating b and subtracting it from log₂ r. This is the exact stochastic-local-linear GHZ distillation/generation resource for algebraic quantum states, not operational LOCC with arbitrary success probability constraints.

More generally the stabilized conversion threshold for consuming m copies of S per n copies of T is determined by supφ(log φ(T)/log φ(S)) when Q̃(S)>1; with the reciprocal convention, the supremal output per input is infφ(log φ(S)/log φ(T)) when Q̃(T)>1. On the positive-subrank class for **both** tensors, subexponential diagonal assistance can be generated from o(n) extra source copies, since Q̃(S)>1, so ordinary asymptotic copy rates with vanishing rate slack agree. Computable b gives effective intervals for these rates: for candidate output/input t=u/v, evaluate b(S^{⊗v},T^{⊗u})/v. Above the limiting rate by δ this is at least δ log₂ Q̃(T)>0; below it the expression vanishes. Using a certified positive lower bound on log₂ Q̃(T), finite rational grid/gap tests locate the rate to arbitrary accuracy. No claim of unassisted equivalence when Q̃(S)=1, of efficient algorithms, of finite-copy optimality or of deciding exact equality.

### D. Arithmetic geometry and logical transfer

For fixed integer tensors S,T, ignore the finitely many primes where a nonzero tensor becomes zero. Let K_p=overline(F_p) and K_0=overline(Q). Even **without effectivity**, (1) implies

$$
\lim_{p\to\infty} b_{K_p}(\bar S,\bar T)=b_{K_0}(S,T).
$$

For fixed n and a, the truth of a_n≤a is first-order with fixed integer parameters. By the characteristic-zero Lefschetz principle (or compactness plus Łoś), it agrees for all sufficiently large p. A finite number of these tests determine m_N. Choose N by (1); m_N approximates both sides uniformly. EFW and decidability further permit an effective search for a prime bound at prescribed rational precision, via integer-coefficient elimination or the finite exceptional-characteristic description for finitely many fixed tests. In particular the asymptotic rank and subrank transfer for fixed tensors via B/C. The usual finite-power Lefschetz principle alone gives only limsup_p b_p≤b_0; the other inequality is exactly the missing exchange of the prime and tensor-power limits.

The analogous ultraproduct assertion covers varying coefficients, not only reductions of a single integer tensor. No conclusion is asserted for unfixed format or for every small prime. All equalities in this section are implications of the conjecture, not established arithmetic rank transfer.

## 4. What can already be proved (and must not be claimed as new conjecture)

**Matrix or diagonal resource case.** If k=2, or both S,T are diagonal tensors up to equivalence, let s,t denote their respective ranks. A rank/diagonal restriction is determined by size, whence a_n=⌈(t/s)^n⌉ and b=max(0,log₂(t/s)). For t≤s all a_n are one. Otherwise a_n≤2(t/s)^n, so 0≤f_n−b≤1/n. Thus N≥⌈1/ε⌉ works with no dependence on coefficients or field. Matrices do not test the genuine multipartite obstruction.

**Fixed source and characteristic: a non-effective finite-witness theorem.** Fix a nonzero S in an algebraically closed field of fixed characteristic. For targets T of fixed format, b(S,T) has Zariski-closed sublevel sets by the regularization argument of [Christandl, Hoeberechts, Nieuwboer, Vrana, Zuiddam (STOC 2025, v2 2026), Theorem 2.2](https://arxiv.org/html/2411.15789v2). To apply it, use on the grouped n-tensor space the function F_n(X)=min a:⟨a⟩⊗S^{⊗n}≽X (set F_n(0)=0). It is subadditive on X because two witnesses occupy disjoint diagonal summands whose restrictions can be added; it is submultiplicative because tensor product composes witnesses, invariant under nonzero scalar multiplication, symmetric under rearrangement of same-format tensor blocks, and bounded by ordinary rank. These are the admissible-functional assumptions. The regularization gives 2^b on nonzero targets. This is an application of their theorem.

Here is why this gives non-effective uniform approximation in the target for fixed source and characteristic, including S=⟨1⟩. Work over a sufficiently large uncountable algebraically closed extension containing a copy over the source's coefficient field of every finite tuple of the given characteristic; finite polynomial existence and each f_n are unchanged by algebraically closed extensions. On a closed sublevel X={T:b≤r}, for any δ>0 the constructible sets {T:f_n≤r+δ} cover X. The nonzero condition can be intersected afterwards; the zero tensor can be included in all the covers. An irreducible component of X cannot be exhausted by countably many proper Zariski-closed subsets over an uncountable algebraically closed field. Thus for each component a covering constructible set is dense and contains a nonempty open subset. Remove those open portions; the uncovered closed subset has strictly lower dimension. Induction on dimension and finitely many components gives a finite subcover. A finite r-grid gives uniform approximation for all targets. This proof uses the known Zariski theorem and classical algebraic geometry, not a new solution of EFW.

It does **not** provide a computable modulus, and does not cover the joint variation of S or all characteristics. In particular, the sublevel sets for the relative ratio can behave differently when the source changes. Calling the fixed-source, fixed-characteristic version the new conjecture would misidentify an already accessible statement.

## 5. Adversarial screen and a falsifiable research plan

- **No arbitrary coefficient manipulations:** the maps are linear, the shapes are fixed before N, and a witness must be valid over the input field. Finite field sizes, real norms, approximate contractions and arbitrary oracle tensor descriptions are not substituted for ACF.
- **No universal characteristic equality:** the fixed matrix diag(1,2) has rank two in characteristic zero and rank one in characteristic two. The candidate predicts large-characteristic limit transfer only; it allows exceptional primes and dimension-dependent bounds.
- **No one-copy claim:** finite costs need not equal regularized costs even in the matrix case. A uniform approximation statement is weaker than bounded exact optimal rate or a finite cut-off for equality.
- **Explicit falsification target:** find fixed k,d,e and ε>0, and a sequence (K_j,S_j,T_j) with b_j bounded away from all the first j block-cost minima by ε. Candidate mechanisms are parameters of unbounded multiplicative order, characteristic-dependent identities in high tensor powers, or a family of tensor orbits whose source-target relative spectra jump only on increasingly late powers. A concrete sequence is required; none is asserted here. A failure of effective computability without failure of finite witness compactness would disprove only the stronger effective clause. The two issues must be researched separately.
- **No fake breadth:** the conjecture does not determine the next matrix exponent, prove P≠NP, decide Shannon graph capacity, or compute arbitrary Hamiltonian ground-state energies. Its consequence is a general arithmetic/logical/quantum **resource calculus**, not a conjunction of separate unsolved equations.

The decisive next work is not another toy estimate. Prove or refute the non-effective varying-source uniformity first, perhaps in 3×3×3 or 4×4×4 families, then address arithmetic transfer and an effective modulus. Develop a finite spectral lower-certificate system complementary to the running-min upper certificates. Check against the December 2026 developments in [OpenAI's tensor geometry release](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) and [Zhou's paper](https://arxiv.org/abs/2611.38525). Prior papers are credited for tensor-rank sublevel polynomial characterization, asymptotic spectral duality and explicit open computability questions; the proposed additional law is uniform effective **relative** conversion over all algebraically closed characteristics.

**Screening verdict:** S* research candidate, not SSS and not admitted as a numbered result. The exact equivalence network joins existing theory with model theory and arithmetic specialization. Ruling on the prior-art novelty, the joint-source case, and truly independent high-impact consequences is necessary before promoting this proposal. All supporting finite tests concern simple classes and do not decide the conjecture.
