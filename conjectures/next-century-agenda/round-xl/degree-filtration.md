# Degree-filtered cycle specialization: fixed-budget transfer and higher-codimension activation

## 1. A canonical typed object that exists before any conjecture

Let X be a smooth projective geometrically connected variety of dimension n over a number field K, with an ample line bundle L, and choose a smooth projective model over a nonempty open S of Spec O_K with L extended. Fix a positive integer D and codimension r. On each geometric fiber Y define V_(r,D)(Y,L,l) as the Q_l-linear span in H^(2r)(Y,Q_l(r)) of cycle classes of effective r-codimensional cycles of L-degree at most D. For a fixed auxiliary prime l, work only on fibers of characteristic not l. In characteristic zero there is also the rational Betti version V_(r,D)(Y,L,B), transported to Q_l by the ordinary comparison. The degree is (c1(L)^(n-r) . Z), and the collection is increasing in D, eventually constant on each fixed fiber, because the ambient cohomology space has finite dimension. This does not bound the eventual D, identify the terminal space with all Hodge/Tate classes, or require rational equivalence to be decidable. Every space is defined unconditionally from the polarized variety. In particular effective cycles are actual points of cycle spaces, not hypothetical motives.

The rank function D↦dim V_(r,D) is an integer-valued step function. It contains information discarded by the terminal algebraic-cycle span. A polarized isomorphism preserves degree and gives exact filtered invariance. A finite morphism pulls back cycles in flat situations and pushes forward cycles in proper situations, with the appropriate projection-formula degree factor; arbitrary rational correspondences need not preserve this filtration. This is intentionally a *polarized geometric* rather than isogeny-invariant object. The polarized rational isogeny obstruction in ordinary-witness-spectrum.md demonstrates the distinction.

## 2. Fixed-budget transfer theorem

**Theorem.** For each fixed (X,L,r,D), there is a finite set S_D of arithmetic primes (enlarging the bad primes of the model) such that at every good geometric special fiber outside S_D and every l different from its residue characteristic, smooth proper specialization identifies

    sp V_(r,D)(X_overline K,L,l) = V_(r,D)(X_overline F_p,L,l).

The identifications refer to compatible geometric specializations; the generic subspace is Galois invariant because all geometric cycles are included. The exceptional set need not be uniform in D. No Hodge, Tate, CM-density or lifting conjecture is used.

Proof. Replace L by a fixed very ample power L^k to embed X relatively in a projective space after shrinking S. On (n-r)-cycles the degrees scale by k^(n-r). Hence we can use this embedding's degree cutoff D'=D k^(n-r) and disregard all larger degrees.

We use the classical bounded-degree parameter theorem: integral projective subvarieties of fixed dimension and bounded embedded degree in fixed P^m are a bounded family, with finitely many Hilbert polynomials as the algebraically closed field varies. This is the ordinary Chow-form/Hilbert boundedness theorem (see Kollár, *Rational Curves on Algebraic Varieties*, I.3, and [Chow variety background](https://web.math.princeton.edu/~kollar/book/chap1.pdf)); no uniform height estimate is assumed. The finite list of corresponding relative Hilbert schemes is projective of finite type over S with universal flat closed subschemes. Take the reduced closure of each generic geometric irreducible component after a finite extension K'/K splitting all of them. There are finitely many. After shrinking the arithmetic base, each component closure is flat and has geometrically integral fibers (generic flatness and openness of geometric integrality in the proper flat family). Remove the finitely many arithmetic primes below the excluded points of the extended base. On this same open the union of the closures covers the fiber: indeed any complement is constructible with empty generic fiber, and its image in the Dedekind base misses the generic point, so is contained in finitely many closed points. Equivalently apply [Stacks Project, Tag 054Y](https://stacks.math.columbia.edu/tag/054Y). This also removes vertical components.

For each generic component choose one closed geometric point (finite extension of K'), and pass to a common finite further extension. Such points exist by finite type over a field. Properness of each projective Hilbert scheme extends each chosen generic point to a section over the integral Dedekind base after restriction, by the valuative criterion at closed points. We have only finitely many components and sections. Their flat universal subschemes have top-dimensional fundamental cycles of the same dimension and degree as the relevant Hilbert polynomial, even if a particular subscheme is nonreduced; each top cycle is effective. Degrees do not exceed the prescribed cutoff.

On a geometric special fiber a connected (indeed geometrically integral) parameter component has constant cohomological class of the universal top cycle. One proof is that flat family members over connected projective parameter components are algebraically equivalent in the fixed ambient fiber: connect closed points by chains of algebraic curves and restrict the flat family, using normalization of the curves if necessary. Algebraic equivalence implies equality of l-adic cycle class. Equivalently this is the usual cycle-class compatibility for flat specialization in a smooth proper ambient family (SGA 4 1/2, cycle class and proper smooth base change). Therefore every bounded-degree irreducible special cycle, parametrized by one of the chosen Hilbert schemes, has class equal to the class of a section's specialization. Sums of such classes of effective cycles add; all degrees of constituents are at most the cutoff. The finitely many section classes sit in the generic bounded-degree span. Smooth proper base change commutes with the proper flat cycle specialization along the section, yielding the desired inclusion from special to generic. The identical argument over the algebraic generic fiber shows that the chosen section classes generate its bounded span; their specializations are effective cycles of the same degree, yielding the reverse inclusion. All exclusions arose from finite algebraic parameter spaces and sections, independently of l. ∎

The only external inputs are classical boundedness, generic flatness, ordinary algebraic equivalence and cycle cohomology base change. The theorem is a finite-budget consequence of them; no claim that these classical tools or this elementary consequence are historically new.

### Consequences (sharp order of quantifiers)

1. Define the generic algebraic span W_0 as the union over D of V_(r,D) in characteristic zero (after l-adic comparison). For a good special fiber define activation cost

       A_(r,p)=inf{D: V_(r,D)(X_p) not contained in sp W_0},

   with value infinity if no new class ever occurs. At every fixed D, outside finitely many primes A_(r,p)>D. Thus along every infinite sequence of distinct good primes at which new algebraic directions occur this cost tends to infinity. The assertion is qualitative and imposes no power-law growth.

2. A rational Betti class α on X_overline K has a cycle realization **if and only if** its l-adic specializations lie in the bounded-degree span of special fibers at infinitely many distinct good primes, for some single fixed finite D and one fixed l (excluding its residue characteristic). For the nontrivial direction choose one prime outside S_D, use the theorem, and descend Q_l membership to rational membership in the Betti comparison: for a rational vector and a rational subspace, tensoring by a field cannot create membership. Conversely, a rational cycle class is a rational combination of a finite collection of integral cycles, all of bounded degree; after finite extension they spread out and specialize at almost all primes. This is a precise conditional reduction from a bounded-residual witness property to rational Hodge on varieties over number fields if the property is established for every rational Hodge class. It is an **equivalent test** for algebraicity, not an independent Hodge conjecture or proof of the residual property. For arbitrary complex varieties a further spread/Hodge-locus issue cannot be ignored.

3. For each good special fiber a Tate completion threshold (minimum D for span of all geometric Tate classes) is finite exactly when those Tate classes are algebraic. This tautological endpoint is not a new conjecture. The mixed activation threshold is finer: it can be infinite even when all Tate classes are algebraic (no rank jump), and it measures new directions rather than a failure of Tate. If Tate is true on a rank-jumping fiber, the new directions still escape every fixed budget as primes go to infinity. The CM exact calibration shows escape can occur at a definite power of p on a single arithmetic model.

These observations explain why it would be misleading to use either a fixed bounded witness principle or terminal span equality as a two-pillar flagship. A genuinely nontrivial new law would need a canonical estimate on the **intermediate degree spectrum** from arithmetic and differential data not already encoding cycle representatives, and would need to prove—not merely state—Hodge/Tate implications.

## 3. Exact higher-codimension activation for a product calibration

Let p>3 be inert modulo 4 and A_p=E_p² as in mixed-cycle-calibration.md, with H the product polarization. Take

    X_p=A_p × P^m,       L=pr_A^*H+pr_P^*h,

where h is the hyperplane class, and m≥1. Let 1≤r≤m+1, d=m+2-r≥1. The generic characteristic-zero comparison fiber is the same product with the CM complex E. The Künneth decomposition of H^(2r)(X)(r) is a direct sum of the allowed components

    H^0(A) h^r,
    H^2(A)(1) h^(r-1),
    H^4(A)(2) h^(r-2),

with terms outside the valid range 0≤power≤m omitted. The only possible change in algebraic span is in the middle factor, and its new dimension is exactly two: the fixed generic algebraic divisor space has dimension four, while at the inert prime all six divisor classes are algebraic. The other summands are generated by the product of linear subspaces with the whole A or a point. This describes the entire geometric Tate vs generic Hodge ranks in this product, without any higher-codimension conjecture (all classes in the stated type are explicit products).

**Theorem.** The exact activation threshold for directions outside the specialized generic span is

    A_(r,p) = d ceil(sqrt(p+1)),         1<=r<=m+1.

In fact the whole quotient of the special algebraic span by the generic algebraic span is generated at exactly that degree.

Proof. Suppose Z is an effective d-dimensional cycle in X_p with a class having a nonzero new middle component u. Intersect Z with d-1 general hyperplanes pulled back from P^m. This produces an effective one-cycle or zero (the basepoint-free linear system either cuts a component properly or misses it); push forward to A_p. By the Künneth formula that pushforward has class u: multiplying the middle term by h^(d-1) produces h^m, while terms with different A cohomological degree integrate to zero in the P^m factor. Its H-degree is the intersection Z·pr_A^*H·pr_P^*h^(d-1). This is nonnegative, and by the binomial expansion and nefness of both pullbacks,

    L^d·Z >= d (Z·pr_A^*H·pr_P^*h^(d-1)).

If u has a nonzero new component its degree must be at least ceil(sqrt(p+1)) by the exact elliptic-square lower bound, which holds for all effective cycles and spans. Thus every new direction needs degree at least the displayed threshold.

Conversely choose the two effective optimal-degree curves C_α and C_(iα) constructed on A_p in mixed-cycle-calibration.md. Take their products with a linear P^(d-1) in P^m. These are effective codimension-r cycles and have degree exactly d H·C, because C has dimension one and the other factor d-1. Their middle components give the two independent quotient directions. Hence the lower bound is attained simultaneously. ∎

This establishes exact positive higher-codimension certificates on product families, not a general higher-codimension Hodge or Tate theorem. The extra dimensions are a controlled Künneth transport, and do not hide an exotic cycle in an unsolved variety. For r=m+1 (d=1) it is the original curve budget; for intermediate r it acquires a genuine geometric degree factor. For zero-cycles or only H^0/H^4 components there is no rank jump.

## 4. A more precise open research question, not an SSS+ nomination

The **degree-filtered geometric cycle spectrum** above is a canonical coupled integral/realization invariant with exact specialization and discriminant calibrations. For fixed arithmetic X,L and r ask about asymptotic upper and lower bounds on the activation thresholds across primes and within individual Frobenius rank strata. Is a polynomial lower gap in the residue characteristic possible after suitable restrictions on variation of the integral endomorphism order, or only a logarithmic one? Can one establish effective upper bounds on Tate completion on uniform projective families, and how do exceptional fibers affect the intermediate rank spectrum?

These are genuinely constructive questions. The unrestricted polynomial completion bound would be stronger than a single geometric Tate assertion on reductions but would not alone imply general Hodge; fixed-degree transfer shows why a second bound independent of p for Hodge classes would simply restate their algebraicity. We leave the questions as an unranked research program, not a Campaign VI SSS+ axiom. A theorem-level independent second major pillar was not found. This is not a barrier-only round: the exact specialization theorem, exact supersingular and ordinary optimal effective cycle certificates, higher-codimension transport and polarized isogeny obstruction are positive structural results in the chosen corridor.

## 5. Exact anti-collapse of a tempting two-ended axiom

For clarity define the naive proposed "two-ended saturation" on smooth projective varieties over number fields with good reductions as the assertion that (a) for each rational Hodge class there is some fixed D with compatible specializations in V_(r,D) at infinitely many good primes, and (b) for every good finite fiber the union over D of V_(r,D) is the geometric Tate invariant space. Then this assertion is exactly equivalent to the conjunction of rational Hodge on that characteristic-zero class of varieties and geometric Tate on those finite fibers.

Indeed (a) is equivalent by Consequence 2 of the fixed-budget theorem. For (b), every effective geometric cycle descends to a finite extension and its class is fixed by a suitable power of Frobenius, so the union is contained in the geometric Tate space. Every algebraic class is a finite linear combination of cycle classes and hence lies at a finite cutoff. Equality therefore holds exactly when all geometric Tate classes are algebraic; this is the finite-extension geometric form of Tate on the stipulated fibers. Descending invariant classes rationally to finite fields, if needed, uses averaging/pushforward along a finite extension; no integral denominator bound is asserted. Conversely the two corresponding Hodge/Tate assertions imply both saturation conditions. This proves the equivalence in both directions, including the need to keep D fixed in (a). It is not a reduction to Tate for finite-field varieties without a smooth arithmetic lift.

This exact anti-collapse is why the manuscript does not nominate a "universal degree-current saturation" by joining (a) and (b) under a single symbol. A genuine new mixed rule would have to deduce them simultaneously from an independent intermediate-scale mechanism, not include them as boundary axioms. The sharp degree and nonreconstruction theorems are positive facts that still matter if both underlying conjectures hold.
