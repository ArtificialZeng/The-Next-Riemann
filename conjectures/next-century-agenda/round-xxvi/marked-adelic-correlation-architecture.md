# AMCA — Adelic Marked Correlation Architecture

**Vertical campaign XXVI–XXVIII, Phase 1. Origin: original proposed formulation (priority not certified). Architectural ceiling: dedicated SSS+ target. Certified maturity: open research proposal with proved conditional reductions and model theorems only; independence from the actual open arithmetic/automorphic assertions remains unproved.** This is a single scale-dependent marked correlation current, not a claim that particular hard conjectures have been proved. Detailed C3 scope and literature comparison are essential to the nomination.

## 1. Canonical sites, spectral marks, finite quotients

Let A be the alphabet consisting of the trivial GL₁ mark, finite-order Dirichlet characters, and all unitary cuspidal automorphic representations π of GL_r over Q with r≥2, in unitary normalization. GL₁ imaginary norm twists are EXCLUDED in this initial alphabet: |.|^{it} would shift a one-point pole to 1+it. A future norm-twist operation must move the residues as well. A higher-rank cusp mark may itself be twisted. For each mark use the standard finite Euler factors L_p(s,π)=∏_{j=1}^{r_p}(1−α_{π,p,j}p^{−s})^{−1}, including the actual ramified factors (r_p≤r). Define

    b_π(n)=0 unless n=p^m, m≥1;
    b_π(p^m)=(log p) Σ_{j=1}^{r_p} α_{π,p,j}^m.

For χ of finite order this is precisely χ(n)Λ(n), and for the trivial mark Λ(n). Take b_π(n)=0 for n≤1. No bounded-temperedness premise is made. On Re s sufficiently large, by the standard Euler product,

    Σ_{n≥1} b_π(n)n^{−s}=−L'(s,π)/L(s,π).

We use this standard normalized logarithmic derivative, not an independently chosen positive Hecke-envelope moment.

Let F be a finite *labelled affine configuration*: integer affine maps L_i(n)=a_i n+b_i with a_i≠0 and pairwise nonproportional coefficient pairs (a_i,b_i) over Q. A configuration with labels π_i is denoted (L,π). Nonprimitive maps are allowed; local obstructions will have zero residue. The distinct/nonproportional condition excludes structural repeated occurrences; actual equality at one input is harmless in the unmarked case, but is a potential marked high-moment obstruction discussed in the audit. For Phase 1 require that the test support avoids every **exact collision** L_i(n)=L_j(n) at integer inputs, by omitting those at most k(k−1)/2 inputs from the sum. This is automatic on every fixed distinct-shift pattern, and on Goldbach except the single central input. Such an omission avoids uncontrolled powers of a single spectral mark. The empty configuration has product 1. A real dilation coordinate t=n/X is retained; the affine arguments L_i(n) are required positive on the test support, so signed slopes (not negative arguments) are legitimate.

The adelic coordinate is x=ι(n) in the profinite completion Zhat=∏_p Z_p. A cylinder test ψ:Zhat→C is locally constant, i.e. depends only on x mod q for some q≥1. Haar probability on Z_p is dx_p. We use actual joint residue testing, not independent samples of n mod p for distinct shifts at the same prime. Write

    W_{p,L}(x_p)=(1−1/p)^{−k} ∏_{i=1}^k 1_{a_i x_p+b_i∈ Z_p^×}.

Its mass is S_{p,L}=(1−ν_p(L)/p)(1−1/p)^−k, where ν_p is the number of roots of the product mod p (if an affine form identically vanishes mod p, ν_p=p). For all but finitely many primes, every slope is nonzero and the roots are distinct: a bad prime divides some a_i or some determinant a_i b_j−a_j b_i. At good p, ν_p=k, so S_{p,L}=1+O_k(p^{−2}). If any local mass is zero define μ_L=0; otherwise product of the probability measures W_{p,L}dx_p/S_{p,L} exists by consistency of its finite products, and multiply by

    S_L=∏_p S_{p,L}.

This is a finite **joint CRT measure** μ_L on Zhat. For admissible L its mass S_L is strictly positive by absolute convergence of the good-prime tail. It is not the product of k independent one-mark laws on independent adelic samples. Every residue test ψ is integrated against the same x. The construction is invariant under relabelling and respects reduction of cylinder level q. If all π_i are finite-order GL₁ characters χ_i, including the trivial ones, define the polar residue measure

    μ_{L,π}(dx)= (∏_i χ_i(L_i(x))) μ_L(dx).

The character is evaluated as the continuous locally constant function on Zhat (zero on nonunits at its conductor primes). If any mark has degree≥2, set μ_{L,π}=0. This latter rule is a conjectural *mixed prime-statistics* prediction, not proved for real cusp marks. It is grounded in Schur orthogonality for the independent finite-image model below and consistent with the classical one-point pole classification. It is exactly the part that must be attacked when real shifted prime Frobenius values are correlated. No arbitrary constant is fitted at the spectral endpoint.

## 2. Definition of the current; one scaling law

For X≥2, a marked affine configuration (L,π), and a test F(t,x)=φ(t)ψ(x) with φ smooth compactly supported in (0,∞), set

    C_X[L,π](F)=(1/X) Σ_{n≥1, no exact collision} φ(n/X)ψ(ι(n)) ∏_i b_{π_i}(L_i(n)).      (1)
    R[L,π](F)=∫ φ(t)dt · ∫ ψ(x)dμ_{L,π}(x).                                        (2)

Call C_X the **marked arithmetic correlation current**. This is a complex distribution (not a positive closed complex-geometric current) on real scale × profinite cylinders, graded by configurations of finitely many distinct affine sites with spectral marks. It is one object generated by the marked prime-power process at the **same integer n**, not a juxtaposition of separately defined prime and spectral pressures. For any finite configuration of possible labelled sites introduce sources z_i and package all of its subconfigurations as the multiaffine generating current

    (1/X) Σ φ(n/X)ψ(ι(n))∏_i(1+z_i b_{π_i}(L_i(n))),

with exact-collision terms in each coefficient separately omitted. Equivalently use (1) coefficientwise; before the omission they are literally coefficients of the product, and exact collisions require an explicit subtraction. Setting z_j=0 deletes a site exactly; permuting sites permutes coefficients, and q-to-q' reduction pushes the same measures. These are intrinsic structural identities. Mixed/connected coefficients can be formed by the usual partition Möbius inversion of the coefficients at a fixed cylinder; their arithmetic information is not exhausted by one-site coefficients. There is no unproved assertion about tensor products of representations or multiplicativity across additive sites. The polar measures use the same coefficientwise configuration rule and projection structure.

**AMCA square-root regularity law (one central open axiom).** Fix positive constants 0<δ<D, slope bound A≥1, macroscopic intercept bound B≥1, k, fixed tuple of marks π, finite level q, and ε>0. There is C depending only on these parameters such that for every X≥2, every pairwise nonproportional L_i with 1≤|a_i|≤A, |b_i|≤BX, and all tests with φ supported in [δ,D] and L_i(Xt)≥δX on its support, and ||ψ||∞≤1,

    | C_X[L,π](φ⊗ψ) − R[L,π](φ⊗ψ) |
      ≤ C X^{−1/2+ε} (||φ||∞+||φ'||_1).                      (AMCA)

In particular the law is on the *same* normed space of cylinder tests, at all orders and markings. Moving offsets within macroscopic bounds are genuinely included; there is no claim of uniform conductor dependence, growing k, or arbitrary polynomials in this Phase 1 statement. The cutoff δ prevents singular small affine arguments. The constants need not be effective. Both primal prime correlations and harmonic spectral modes are projections of this one law. A weaker fixed-configuration version would already imply the fixed affine tuple and automorphic pillars below but cannot automatically yield moving Goldbach.

The strong square-root law is a concrete version of a marked point-process central scale/law of large numbers: after division by X and subtraction of the local residue current, every fixed mixed cylinder component is ≤X^{-1/2+ε}. It is stronger than merely specifying leading residues of single Dirichlet series, and unlike a purely multiplicative pressure there are shared additive inputs and cancellation between complex mark products. At finite levels it makes explicit predictions even when the ordinary unmarked prime-tuple problem is replaced by correlations twisted by nontrivial automorphic marks. Its eventual higher-level compatibility and quantitative renormalization are a research program, not an established cohomology theory.

## 3. Spectral/Mellin layer (a consequence, not another axiom)

For FIXED L, mark list and ψ, form the distribution-valued Dirichlet transform

    D[L,π;ψ](s)=Σ_{n≥1,no exact collision} ψ(ι(n)) ∏_i b_{π_i}(L_i(n)) n^{−s}.

For affine maps with negative slope, use the transform only for the positive range and the sum is finite; to infer a pole for fixed patterns use ALL positive slopes. For general marks start at Re s sufficiently large, since no Ramanujan bound is assumed. The marks grow at most polynomially in n (the standard local factors have polynomial growth for these fixed representations). In the eventual positive, positive-slope regime, AMCA implies this transform extends to Re s>1/2 with no pole other than a simple principal part μ_{L,π}(ψ)/(s−1). Here is an explicit proof.

Choose a smooth ρ(t) equal to 1 for 0≤t≤1 and zero t≥2, and η(t)=ρ(t)−ρ(2t), supported [1/2,2]. For n≥1, Σ_{j≥0}η(n/2^j)=1 by telescoping. For any compact K⊂{Re s>1/2}, choose ε<min_K Re s−1/2. For all sufficiently large j, with X=2^j, the fixed positive-slope L_i obey positivity cutoff with common δ,D. Take φ_s(t)=η(t)t^{−s}; its indicated norm is bounded uniformly on K. For a general fixed ψ scale by its sup norm. Each dyadic Mellin block is

    Σ_n η(n/X)n^{-s} ψ(n)∏ b_{π_i}(L_i(n))
      = X^{1−s} μ_{L,π}(ψ) ∫η(t)t^{-s}dt + O_K(X^{1/2−Re s+ε}).

Each error is holomorphic in s (finite sum minus entire main expression); errors sum normally over j in the given half-plane. The main terms are a geometric series in 2^{1−s}, apparently with additional poles on Re s=1. These cancel exactly: for Re s>1,

    ∫η(t)t^{-s}dt = (1−2^{s−1}) ∫ρ(t)t^{-s}dt

as an identity after analytic continuation from Re s<1 where the right integral converges (η compactly supported gives entire left side). The ρ integral extends meromorphically with sole pole at s=1; from Re s<1, ∫₀¹ t^{-s}dt=1/(1−s), plus an entire compact part. Multiplication by 1/(1−2^{1−s}) gives −2^{s−1} times that ρ integral, hence residue +1 at s=1 and no other poles. A finite initial prefix omission multiplies the geometric sum by an entire factor equal to 1 at s=1; individual initial blocks are entire. Alternatively the identity on the initially convergent half-plane follows by partition of unity integrating t from 1 to infinity, differing by bounded-scale integrals only. Thus the claimed Mellin regularity is a rigorous projection of the uniform law, with no unproved spectral theorem needed. For any actual solution, inverse Mellin estimates or sharper oscillatory main terms would form a spectral calculus; Phase 1 does not assert such beyond (AMCA).

## 4. Pillar A: general cuspidal automorphic GRH

Fix any mark π on GL_r(A_Q), r≥2 unitary cuspidal, L(n)=n and ψ=1. The residue rule gives exactly zero. Section 3 now makes −L'(s,π)/L(s,π) holomorphic Re s>1/2 by equality on its initial Euler product half-plane and uniqueness of analytic continuation. The classical standard analytic continuation and functional equation for GL_r cuspidal standard L-functions (Godement–Jacquet) are the only global L-function inputs; no 2026 result is used. Standard L(s,π) is entire for r≥2. If it has a zero in Re s>1/2, its log derivative has a simple pole of nonzero integer residue: factor locally L(s)=(s−s₀)^m g(s) with g(s₀)≠0. This contradicts holomorphy. The completed standard L-function has the functional equation relating π to its contragredient at 1−s, and is entire; its gamma factors have no zeros. In Re s>1/2 the completed function is nonvanishing (finite L nonzero; any gamma pole would contradict entireness). Apply the same result to the contragredient and the functional equation. Every nontrivial completed zero must therefore lie on Re s=1/2. This is generalized RH for the standard L-functions of ALL such cuspidal π, including nonalgebraic Maass forms and not just finite-image representations. We assert no proof of functoriality or BSD rank equality. Dirichlet version follows from the same argument with finite-order χ, residue equal to zero for a nonprincipal primitive χ and pole of ζ at1 for the trivial mark, but recent 2026 Dirichlet/ERH proof announcements mean we do NOT count that as a new independent future pillar. The higher-rank general automorphic assertion is the target.

Note the one-site half-plane statement is essentially the usual logarithmic-derivative criterion for GRH, no novelty credit in isolation. What the current adds is the mixed coefficients involving additives and arbitrary marks, also present in (1). Rankin–Selberg low moments alone are insufficient to establish the required scale correlation estimates.

## 5. Pillar B: Dickson and binary Goldbach, with genuinely uniform movement

All marks now trivial, ψ=1. Let L_i be fixed nonproportional primitive positive-slope affine maps, admissible (no local obstruction). Take a nonnegative φ supported inside (1,2), with positive integral. For X large enough AMCA applies with fixed slope, intercept and cutoff bounds. As shown in Section 1 S_L>0. Thus the weighted correlation (unnormalized) is

    Σ_n φ(n/X)∏Λ(L_i(n)) = X S_L ∫φ + O(X^{1/2+ε}),

with exact collisions omitted (at most k(k−1)/2). Since values lie in [cX,CX], the number of n for which any L_i(n) is a proper prime power is O_{L,k}(√X log X): for a value ≤CX, count p^m, m≥2 by summing (CX)^{1/m} up to log_2(CX); each value has at most one preimage in a nonconstant affine form. Each tuple weight is O((log X)^k), so their total is o(X). The remaining contributing n give prime tuples, and in the support every log L_i(n)=log X+O(1). Consequently

    Σ_{all L_i(n) prime} φ(n/X) = (S_L∫φ+o(1)) X/(log X)^k.

This proves infinitely many simultaneous primes for every admissible fixed affine system in the stated class, including the full fixed prime k-tuple (Dickson) infinitude assertion, with a smoothed Hardy–Littlewood main term. It uses no sieve guess beyond the axiom; the positive constant derived from CRT is essential. For τ fixed with sufficiently large X, one can approximate indicators of compact intervals by smooth φ above and below to obtain the usual fixed proportional-interval formulation, not needed for infinitude.

For binary Goldbach take X=N even, L₁(n)=n,L₂(n)=N−n, trivial marks, ψ=1, nonnegative φ supported in (1/3,2/3). The slopes are ±1 and intercepts bounded by X, positivity cutoff holds, no proportional forms. Omit n=N/2 only to respect the collision convention (one term negligible). At p=2, ν_p=1 so S_2=2. At every p>2, regardless of N, ν_p≤2; hence S_{p,L}≥p(p−2)/(p−1)^2, whose product over odd primes is positive by summability of 1/(p−1)^2. Thus S_L≥c>0 uniformly in N. Uniform AMCA gives a main term ≥c X∫φ and error O(X^{1/2+ε}) with a constant independent of even N. The same proper-power deletion is uniform, and gives a prime pair for every sufficiently large even N. More precisely the smoothed prime-pair count is (S_L∫φ)N/(log N)^2 + o(N/(log N)^2) uniformly. Uniform boundedness above of S_L is not needed for positivity; for the displayed normalized count with uniform *additive* little-o at fixed weight approximating logs, note S_L≪1+loglog N (or the elementary bound ≪(loglog N)^C from the primes dividing N). To see this, relative to the all-distinct odd-prime product the extra ratio is ∏_{p|N,p>2}(p−1)/(p−2); split p≤(log N)^2 and larger, use Mertens plus #p|N ≤log N/log2. This is o(log N). In particular replacing logs by log N causes only o(N/(log N)^2) error. This gives eventual Goldbach, NOT the assertion that all small even N have already been checked up to its ineffective threshold. No nonlinear polynomial Bateman–Horn or n²+1 implication is claimed from the affine statement.

We deliberately use higher-rank GRH and fixed/moving additive prime patterns as two different pre-existing mathematical pillars; we do not count RH/Dirichlet GRH proof announcements twice. The single uniform marked-current law yields both through removal of its local residue and two different tests of the same operator.

## 6. A mixed prediction beyond the endpoint implication pair

There is a testable, specifically mixed consequence even for an actual classical finite-image cusp form. Take E the S₃ splitting field of x³−2 and its standard two-dimensional irreducible representation. As in earlier finite-image calibrations it is induced from a finite character of the cyclic cubic group over Q(√−3); the associated Hecke theta series is a cuspidal GL₂ weight-one form. These are standard classical inputs. For all good primes its trace on identity, 3-cycle, transposition is 2,−1,0. Consider n=p and n+6=q both prime, p≡1 mod3, with smooth weight φ(p/X) and positive integral. The residue μ for shifts 0,6 with cylinder n≡1 mod3 is positive: both positions are units mod3, all other critical factors are admissible. Both Frobenius elements are even (quadratic subfield Q(√−3)); on each even conjugacy class the indicator of identity is (1+trace_std)/3. In a product of marked weights the trace of the standard form occurs precisely as b_π(p)/log p at primes. Higher prime powers may be removed from every term in this finite-image example because all local eigenvalues are bounded by one (finite many ramification factors harmless). The same O(√X polylog X) deletion applies as for unmarked tuples. The base tuple and the single/double standard-mark assignments have identical local configurations; the residue of any assignment with a standard mark is zero. Divide each weighted sum by (log X)^2 and then by the unmarked conditional count (positive and asymptotic to the CRT mass times X/(log X)^2). It follows that the two local standard traces each have conditional mean tending to zero, and their product has conditional mean tending to zero. Consequently AMCA predicts:

    fraction(first prime completely split) →1/3,
    fraction(second prime completely split) →1/3,
    fraction(both completely split) →1/9

within this selected prime-pair family, with the same smooth weight. This does not follow from a mere equality of the two single-prime marginal fractions (e.g. joint probability could instead be 1/3). It is a concrete *mixed arithmetic–automorphic* prediction; the formal nonfactorization models in the companion manuscript prove the joint law contains precisely information that the two separate projections can miss. The example uses a classical finite-image form; general cusp marks of unbounded prime powers may need additional estimates before prime-power removal, so no unconditional joint Sato–Tate claim is made. Neither unmarked prime-tuple asymptotics nor general automorphic GRH is used as a proved hypothesis here; every asymptotic in this paragraph is conditional on the one AMCA axiom.

## 7. Additional spectral pillar: finite-place generalized Ramanujan from localized moving marked tests

The *same uniform choice of test norm* in (AMCA) yields another nontrivial implication, without invoking the RMDT hypothesis or separate prime-distribution premise. Let π be degree≥2 and p any unramified prime. Put M=max_j |α_j|. Suppose M>1. Let I be the indices with modulus M, write θ_j=α_j/M on I. By compactness of the torus (or simultaneous pigeonhole approximation), infinitely many positive integers m→∞ satisfy θ_j^m→1 simultaneously. Explicitly every sequence of integer powers has a convergent subsequence; taking differences of indices with increasing gaps gives unbounded positive returns arbitrarily close to identity. If the orbit is finite, use multiples of its period. In particular choose any k distinct nonnegative fixed integers v_1,…,v_k with |θ_j^{v_i}−1|≤1/8 for every j∈I; enough such returns exist. When m runs through the return sequence, the normalized maximal contributions to Σ_j α_j^{m+v_i} have real part tending to Σ_{j∈I} Re θ_j^{v_i}≥7|I|/8. Smaller modulus terms tend to zero relative to M^{m+v_i}. Therefore for all sufficiently large m along this sequence and each i,

    |b_π(p^{m+v_i})| ≥ (log p)(|I|/2) M^m.

Now set X=p^m, choose all k marks equal to π and the affine forms L_i(n)=n−X+p^{m+v_i}. They are pairwise nonproportional because intercepts are distinct. Their slopes equal 1 and intercepts are bounded by B X for a fixed B depending on p and the chosen v_i (NOT on m). Choose φ_X(t)=φ₀(X(t−1)), where φ₀ is a nonnegative smooth bump with φ₀(0)=1 and support strictly inside (−1/3,1/3). Its sup norm and integral of absolute first derivative are constant in X, support in [1/2,2] eventually, and all L_i(Xt)≥X−1/3 there. For integer n, only n=X occurs. Exact collisions do not occur. Since every spectral mark has degree≥2, the predicted residue vanishes. AMCA with fixed k and its fixed marks/geometry constants gives

    |∏_i b_π(p^{m+v_i})| ≤ C X^{1/2+ε}.

The preceding lower bound implies M^{km}≤C' p^{m(1/2+ε)}, hence k log_p M≤1/2+ε by letting m→∞. Choosing k arbitrarily large contradicts M>1. Unitarity of the central character gives ∏_j |α_j|=1 at an unramified place, so all |α_j|=1. Thus the same law yields the full **unramified finite-place generalized Ramanujan** assertion. It does NOT prove the archimedean or ramified version.

The localized test is legitimate precisely because AMCA controls ||φ||∞+||φ'||₁, not an X-dependent high-derivative constant. The geometry is genuinely moving: no fixed-pattern theorem supplies these intercepts. This proof uses neither the RMDT zero-free assertion nor a low-moment estimate and does not rely on reconstructing local parameters from a single static trace. The infinitely many returns prevent cancellation of the maximal-radius trace terms; k independent chosen sites all probe the same exceptional prime at different power exponents. The deduction also exposes the sharp burden of the axiom: any non-tempered prime (if one exists) would violate the single-scale joint current law by this construction. In the actual Dirichlet/automorphic setting, proving that the combined GRH, RP and unmarked additive assertions do not imply the remaining mixed estimates is still not established; the model-level separation in the grounding paper is the precise current anti-collapse result.
