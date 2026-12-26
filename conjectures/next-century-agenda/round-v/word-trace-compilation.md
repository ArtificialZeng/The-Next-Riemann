# Original — Uniform Word-Trace Compilation (UWTC)

**26 December 2026 UTC. Origin: Original proposed group-action representation principle, inspired by subgroup tests and metric group logic. Screening: speculative S*, not SSS.** The known undecidability theorem for general subgroup tests is not claimed as new. The proposed increment is a uniform actionwise compilation into elementary word observations with unrestricted auxiliary permutations, rather than merely reducing one global decision problem to another.

## 1. Exact central question

Let F_k be the free group on k generators and σ an action of F_k on a nonempty finite set V, specified by k permutations. A finite subgroup test T chooses a challenge with rational probability from a finite list; a challenge specifies words w_1,…,w_r∈F_k and a Boolean predicate on the bits 1_{σ(w_i)x=x}, where x is a uniformly random member of V. Its average acceptance is T(σ)∈[0,1]. The sofic value is the supremum of T(σ) over all finite actions.

A **word-trace test** L is a much smaller syntactic class: every challenge asks only whether one specified group word fixes x or does not fix x. Its score is a rational convex combination of single-word normalized fixed-point fractions and their complements. Equivalently it is a bounded affine functional of normalized permutation character values. The objective can use new generator variables but contains no Boolean conditions on jointly observed words.

For a finite base action σ of F_k and a word-trace test L on F_{k+l}, define

$$
E_L(\sigma)=\sup_{d\ge1}\sup_{\tau:\,\tau|_{F_k}=\sigma^{\oplus d}} L(\tau),
$$

where τ is an arbitrary finite permutation action on d disjoint copies of V, with the first k generators acting exactly as the given base action on every copy. The l auxiliary generators are arbitrary permutations of the entire enlarged set, not assumed to be fiber shifts or to preserve the copy index.

**Conjecture (uniform word-trace compilation).** There exists a fixed rational c∈(0,1] and a total computable transformation that, given an arbitrary finite subgroup test T and rational ε>0, produces a word-trace test L (allowing finitely many extra generators, depending on T,ε) such that, for **every** finite base action σ,

$$
\boxed{|E_L(\sigma)-(1-c+c,T(\sigma))|\le\varepsilon.}
$$

The coefficient c is absolute; it must not shrink with the size of the original predicate. The same affine transformation works actionwise, not just after optimizing over all σ. A weaker reformulation that matches arbitrary global supremum values without preserving base actions is not the proposed principle.

If true, every higher-order subgroup-test optimization becomes an existential elementary trace optimization after controlled amplification of the underlying finite action. This could turn the syntax of metric group laws into a universal representation of finite action observables.

## 2. A sharp obstruction: full word characters do not determine joint fixed-point tests

Let G=V₄={0,a,b,a+b}, viewed additively, and consider two G-actions, each on six points:
- A is the disjoint union of the three two-point coset actions G/H for the three order-two subgroups H of G.
- B is the regular four-point action together with two fixed points.

The identity fixes all six points in both. Every nonidentity element belongs to exactly one order-two subgroup. In A it fixes the two points of that quotient and no others; in B it fixes exactly the two singletons. Thus the full permutation characters agree, for **all group elements and hence all words** in generators of G.

But the simultaneous fixed-point fraction of a and b is 0 in A and 1/3 in B: no point of a two-point orbit is fixed by both independent generators, while both singleton points are. Consequently every affine or nonlinear function of the entire single-word trace vector takes the same value on A and B, yet even the two-word intersection differs by 1/3. No such trace-only statistic can approximate this intersection on all finite actions with uniform error <1/6.

This obstruction persists for constructions that only take disjoint sums and Cartesian products/powers of the given action, because normalized word character values in sums are weighted averages and those in products multiply. Equal full characters imply equal such derived trace data. It does not rule out new arbitrary generators, which are essential to the conjecture.

The example is the familiar distinction between permutation characters and stabilizer distributions made into an exact quantitative obstruction. We do not claim that equal-character nonequivalent actions are new in themselves.

## 3. Unconditional representation theorem with controlled auxiliary fibers

There is a simple exact positive result if the auxiliary action is constrained to independent fiber translations.

Given σ on V and words w_i for i∈S, write r=|S|. Use the lifted action on V×(Z/3Z)^r, leaving the new coordinates fixed for original generators. For each i introduce a translation permutation

$$
t_i(x,z)=(x,z+f_i(x)e_i),\qquad f_i:V\longrightarrow\mathbb Z/3\mathbb Z,
$$

where e_i is a private coordinate. Let g_i be the lifted permutation σ(w_i), and define the word U_S=\prod_{i\in S}[t_i,g_i] with [t,g]=tgt^{-1}g^{-1}.

A direct calculation shows that the i-th commutator translates the i-th coordinate at base point x by f_i(x)−f_i(g_i^{-1}x); the base point is unchanged. Because the fiber coordinates are disjoint, the product fixes a point if and only if all these differences vanish. If x is fixed by all original w_i, every difference vanishes independently of all choices f_i. Conversely, choose f_i a proper three-colouring of every nontrivial cycle of σ(w_i), assigning any colour to its fixed points. This makes each difference nonzero exactly where the corresponding w_i moves x. Hence

$$
\boxed{
\min_{f_1,\ldots,f_r}\operatorname{FixRate}(U_S)
=\Pr_{x\in V}[\ \sigma(w_i)x=x\ \text{ for every }i\in S\ ] .}
$$

This is an exact joint fixed-point statistic represented by one word with auxiliary translations. It works for every finite base action, including the equal-character obstruction above. It is not a proof of the conjecture because UWTC permits arbitrary auxiliary permutations, with no externally imposed fiber structure.

There is also a randomized two-colour version: replace each private Z/3 coordinate by a single shared Z/2 coordinate, and choose independent uniform tag bits f_i(x) for every i,x. At fixed x the combined commutator is the identity on the fiber if the sum of independent differences vanishes. If every w_i fixes x this is certain; otherwise one difference is an independent fair bit. Thus

$$
2\,\mathbb E_f[\operatorname{FixRate}(U_S)]-1
=\Pr_x[\text{every }w_i\text{ fixes }x].
$$

Every Boolean function in a challenge is a multilinear polynomial in the fixed-indicator bits (by finite inclusion-exclusion). These identities therefore give an exact randomized linear representation of all subgroup tests through controlled commutator observations. They do not normalize away an arbitrarily large coefficient sum or force the random tags in an unrestricted maximization. Those are substantive new obstacles, not details to be omitted.

## 4. Conditional computation consequence; exact status of the gap

The definition of E_L gives

$$
\sup_{\sigma} E_L(\sigma)=\sup_{\tau}L(\tau).
$$

One inequality is immediate; the other takes the base restriction of an arbitrary finite τ and d=1. Under UWTC, taking suprema in the actionwise inequalities yields

$$
|\operatorname{val}_{sof}(L)-(1-c+c\operatorname{val}_{sof}(T))|\le\varepsilon.
$$

In [Bowen–Chapman–Lubotzky–Vidick, The Aldous–Lyons Conjecture I](https://arxiv.org/abs/2408.00110), together with [Bowen–Chapman–Vidick, part II](https://arxiv.org/abs/2501.00173), the sofic value of general subgroup tests has a halting reduction. The actual Corollary 7.5 of part I has perfect YES completeness and an input-dependent computable NO deficit λ(M)>0 (one can use a bound of form 2^{−poly(|M|)}); it is not asserted to be an absolute constant. Applying the conjectural compiler with ε<cλ(M)/8 and a sufficiently accurate word-trace value estimator would give an algorithm deciding whether M halts, impossible. Thus:

> Under UWTC, no uniform algorithm can approximate the optimum of elementary single-word permutation trace tests to arbitrary prescribed positive rational accuracy.

This consequence does not require polynomial-time compilation. It distinguishes elementary metric group language from arbitrary joint subgroup predicates. A fixed-gap undecidability theorem for general subgroup tests would transfer up to an absolute factor c from this compiler, but the cited current reduction does not establish that stronger input. A weaker compiler whose positive attenuation c_T depends computably on T would already suffice for the variable-precision undecidability consequence. The absolute-c assertion is a stronger robustness goal. Constant-gap amplification for these elementary tests is a separate natural sequel, not a proved consequence.

The result would complement the classical exact undecidability of finite-group equations and the 2026 [nonsofic-group developments](https://arxiv.org/abs/2608.02025): the question is the expressive power of elementary quantitative **word** constraints, not existence of a first nonsofic group (already announced in 2026). Existing [metric-approximation/stability work](https://arxiv.org/abs/1708.00691) and [2026 constraint stability and action traces](https://link.springer.com/article/10.1007/s11856-026-2953-0) are related, and the aforementioned subgroup-test paper discusses the difficulty of linear constraint reductions. We did not locate the exact uniform base-action preserving compilation statement in the focused search. It is a new proposed structural problem, not an established open-problem name or a guaranteed first formulation.

## 5. What survives rapid AI growth?

A solution would reveal whether nonlinear local group-action observations are merely an alternative language for elementary trace constraints or represent a genuinely stronger structure. It is a statement about expressive equivalence for arbitrary finite actions, not a challenge to enumerate a large finite group. Even a refutation is generative: exhibit an invariant that elementary extensions cannot recover, quantify the indispensable order of joint observations, and classify the resulting semantic hierarchy. A positive solution gives a reusable translation mechanism, and subsequent work can target gap amplification, bounded relator length and occurrence, and metric approximation of groups. The controlled-fiber theorem supplies a rigorous starting point, while the two-action obstruction shows why naive linearization is impossible.

Current evidence leaves major open normalization and unrestricted-extension soundness issues. These are why the candidate remains S* speculative rather than receiving an SSS nomination just because it is related to noncomputability. 
