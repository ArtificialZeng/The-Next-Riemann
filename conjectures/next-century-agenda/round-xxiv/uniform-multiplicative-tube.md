# Uniform complex tubes for bounded multiplicative weights

**Result:** unconditional, elementary (apart from classical elementary prime-sum estimates, proved below). It settles the reverse implication of Round XXIII RMDT and its finite joint version. The key is to normalize the Dirichlet convolution by its finite Euler product and control the cutoff one decreasing prime at a time; taking absolute values of the entire oscillating product too early would lose a power of log X. Novelty of this proof/precise uniform formulation is a research claim, not certified priority.

## 1. Uniform theorem

Fix k, R, A, B with k≥1, R>0, A≥1, B≥0. Let a_j be positive multiplicative functions, a_j(1)=1, satisfying, for every prime and m≥1,

    1 ≤ a_j(p^m) ≤ A(m+1)^B,  j=1,…,k.

They may even vary with X. For integer X≥2 and w in C^k set f_w(n)=∏_j a_j(n)^{w_j}, Z_X(w)=X^{-1}Σ_{n≤X} f_w(n). There exist δ,c,C>0 and X₀, depending only on the displayed fixed parameters, such that on the polydistance tube T_δ={w: exists u∈[0,R]^k, max_j |w_j−u_j|<δ}, for every X≥X₀,

    Z_X(w) = E_X(w) C_X(w),
    E_X(w) = ∏_{p≤X} [(1−1/p) Σ_{m≥0} f_w(p^m)/p^m],
    Re C_X(w) ≥ c, |C_X(w)| ≤ C,

and all factors of E_X are nonzero there. In particular the tube is uniformly zero-free without any distribution or limit hypothesis at the primes. On a thinner tube, for the holomorphic logarithm normalized at w=0,

    log Z_X(w) = Σ_{p≤X} (f_w(p)−1)/p + O(1).                 (1)

The O(1) holomorphic function and all fixed-order complex derivatives on a further thinner tube are bounded uniformly. In particular all polynomially bounded Ramanujan envelopes of Round XXIII are covered (d_r(p^m)≤(m+1)^{r−1}). This holds even for arbitrary changes of values a(p)∈{1,4} over double-exponential blocks.

### Prime-sum input

We only use Σ_{p≤y} log p/p=log y+O(1), Σ_{p≤y} 1/p=loglog y+O(1) for y≥2, the first uniformly in endpoints. For completeness, Chebyshev's bound θ(y)=Σ_{p≤y} log p=O(y) follows by bounding θ(2n)−θ(n) by log binom(2n,n)≤2n log2 and summing dyadically (integer endpoint errors are harmless). Summing θ(y^{1/m}) gives ψ(y)=Σ_{n≤y}Λ(n)=O(y). From log n=Σ_{d|n}Λ(d), summation and replacing floors give yΣ_{d≤y}Λ(d)/d=Σ_{n≤y}log n+O(ψ(y))=y log y+O(y). The terms p^m,m≥2 have convergent total log p/p^m, proving the first bound. Partial summation gives the second with uniform bounded error. One consequence, used repeatedly, is that for t_p=log p/log X, all finite intervals I of length |I| satisfy

    Σ_{p≤X, t_p∈I} t_p/p ≤ |I| + O(1/log X),                 (2)

including open/closed endpoints (individual jumps bounded). For 0≤β≤β₀<1 and 0<ε≤1,

    Σ_{p≤X^ε} t_p^{1−β}/p ≪_{β₀} ε^{1−β}.                 (3)

This follows by partial summation against Σ_{p≤y}log p/p=log y+O(1), or dyadically splitting t_p in (ε 2^{−j−1},ε2^{−j}], retaining only nonempty bands. In a nonempty band its upper endpoint is at least log2/log X, so the endpoint error in (2) is absorbed. All constants below are uniform in the allowed weights.

## 2. Convolution and normalized complex measures

Write h_w=μ*f_w, where μ is the Möbius function; h_w(1)=1 and h_w(p^m)=f_w(p^m)−f_w(p^{m−1}). Thus f_w=1*h_w. In any fixed bounded enlargement of the real box, |h_w(p^m)| and its first derivatives are bounded by C(m+1)^D for fixed C,D (logs may be absorbed by increasing D). All the series with p^{-m} therefore converge uniformly near the box. Define

    s_p(w)=Σ_{m≥0} h_w(p^m)/p^m=(1−1/p)Σ_{m≥0}f_w(p^m)/p^m.

For u in the real box s_p(u)≥1. Also |s_p(w)−s_p(u)|≤Cδ/p whenever max |w_j−u_j|<δ, by integrating derivatives along the line segment. Choose δ small once and for all so Re s_p≥1/2. In particular the normalized complex measure

    ν_p = (1/s_p) Σ_{m≥0} h_w(p^m)/p^m · δ_{m t_p}

is defined and has total mass 1. For a prime set J⊂{p≤X}, let ν_J=*_{p∈J}ν_p, including point mass at 0 for empty J. Put T_p=Σ_m |h_w(p^m)|/p^m, V_p=T_p/|s_p|, and ρ_p=(1/T_p)Σ_m |h_w(p^m)|/p^m δ_{m t_p}, a probability. For their convolution ρ_J, the total variation measure satisfies |ν_J|≤(∏ V_p)ρ_J. This inequality holds even if several prime-power products yield the same point, by the triangle inequality. The probability of 0 in ρ_p is 1/T_p≥c₁>0.

Uniform local Taylor estimates give, for large p,

    log V_p ≤ (|h_w(p)|−Re h_w(p))/p + O(1/p²).

At real u the first coefficient h_u(p)=f_u(p)−1≥0. Since |h_w(p)−h_u(p)|≤Cδ, the numerator is at most C'δ. The finitely many small p contribute uniformly bounded factors, so with β=C'δ and δ chosen so β≤1/4,

    ∏_{q∈J, q>p} V_q ≤ C (log X/log p)^β = C t_p^{-β},
    ∏_{p≤X} V_p ≤ C (log X)^β.                               (4)

These are the only places where complex total variation grows with X. No assumption on phase cancellation of whole integers has been made.

## 3. A uniform local concentration bound away from zero

Let S_J be a sum of independent variables with laws ρ_p, p∈J. For any interval I⊂[a,∞), a>0, write S_{−p}=S_J−Y_p. Size-biasing gives

    a Pr(S_J∈I) ≤ E[S_J 1_{S_J∈I}]
      = Σ_{p∈J,m≥1} m t_p (|h_w(p^m)|/(p^m T_p)) Pr(S_{−p}∈I−m t_p).

Since S_J has the displayed S_{−p} distribution when Y_p=0, Pr(S_{−p}∈H)≤T_p Pr(S_J∈H) for every measurable H. Substitution and integration against the law of S_J bound the right side by

    sup_{s≥0} Σ_{p∈J,m≥1: m t_p∈I−s} m t_p |h_w(p^m)|/p^m.

The m=1 part is ≤C(|I|+1/log X) by (2), since the prime coefficients are uniformly bounded. For m≥2 the sum even without the interval condition is ≤C/log X because Σ_p Σ_{m≥2} m log p (m+1)^D/p^m converges. We conclude that

    Pr(S_J∈I) ≤ (C/a)(|I|+1/log X).                           (5)

The bound is uniform even if J contains very few primes, and does not assert atom-free laws at 0. It is specifically the positive-distance cutoff t=1 that makes it useful.

## 4. Removing a small-prime sector after normalization

For F_J(v)=ν_J([0,v]) (zero for v<0), adding a new prime p to J changes F_J(1) by

    F_{J∪{p}}(1)−F_J(1)
      = Σ_{m≥1} [h_w(p^m)/(s_p p^m)] (F_J(1−m t_p)−F_J(1)).  (6)

Suppose J consists only of primes larger than p. If m t_p≤1/2, the last difference is an interval near 1, and (4),(5) bound its modulus by C t_p^{-β}(m t_p+1/log X). If m t_p>1/2, it is bounded by total variation C t_p^{-β}, no larger than 2C t_p^{-β} m t_p. Since t_p≥log2/log X and |s_p|≥1/2, both bounds imply

    |F_{J∪{p}}(1)−F_J(1)| ≤ C t_p^{1−β} Σ_{m≥1} m |h_w(p^m)|/p^m
                          ≤ C t_p^{1−β}/p.                 (7)

Crucially, the normalization means the already added large-prime measures occur here, not the large-variation full product. Telescope primes in decreasing order and apply (3). For P={p≤X} and J_ε={X^ε<p≤X},

    |F_P(1)−F_{J_ε}(1)| ≤ C ε^{1−β}                         (8)

uniformly at every point of the complex tube. This bound includes all higher powers and primes p small enough that their local h coefficients may be signed even at real u.

## 5. Uniform positive lower bound in the real region and its complex continuation

For u real in the box, restrict first to primes p>X^ε and discard every m≥2 in ν_p, renormalizing the two remaining terms (m=0,1). The resulting measures are ordinary Bernoulli probabilities because h_u(p)≥0. The total variation difference per prime is O(p^{-2}), uniformly, and their normalized total variations are 1+O(p^{-2}) before replacement. Telescoping gives O(Σ_{p>X^ε} p^{-2})=o(1) for each fixed ε>0. Call the resulting sum S_ε.

Choose η∈(0,1/2) sufficiently small depending only on the bound H for h_u(p). For all sufficiently large X, the expected contribution from X^ε<p≤X^η (if ε≤η) is ≤H Σ_{p≤X^η}t_p/p≤H(η+O(1/log X))≤1/4. Thus the probability that this part is ≤1 is ≥3/4. The independent event that no prime p>X^η is selected has probability

    ∏_{p>X^η,p≤X}(1+h_u(p)/p)^{-1} ≥ exp(−HΣ_{p>X^η,p≤X}1/p) ≥ c₂>0.

Hence Pr(S_ε≤1)≥3c₂/4 uniformly in u and ε≤η, for X sufficiently large. This is a bounded positive lower, not a statement that the cutoff factor tends to one or to a universal Gamma factor.

Now choose ε>0, fixed and tiny, so C ε^{3/4}≤c₂/16 in (8); take ε≤η. On J_ε the norm of the difference ν_p(w)−ν_p(u) is ≤Cδ/p by the same uniform derivative bound as in Section 2. Telescoping and (4) show

    ||ν_{J_ε}(w)−ν_{J_ε}(u)||_{TV} ≤ Cδ ε^{-β}(1+log(1/ε)).

Choose δ still smaller, keeping β≤1/4, to make this ≤c₂/16. For X≥X₀ the discarded higher-power error is also ≤c₂/16. Equation (8) then gives Re F_P(1)≥c₂/2 (or any smaller positive constant), while |F_P(1)| is bounded by the same estimates and the Bernoulli probability ≤1. The order of choices matters: η first, then ε, then δ, then X₀. None depends on the individual weights.

## 6. Exact integer floor, not a smoothed substitute

By f_w=1*h_w,

    Z_X(w)=Σ_{d≤X} [h_w(d)/d] [d floor(X/d)/X].

Every such d uses primes p≤X. Expanding the independent prime-power measures shows exactly that Z_X/E_X=∫ K_X(v) dν_P(v), where K_X(v)=0 for v>1, and for v≤1 it is exp((v−1)log X) floor(exp((1−v)log X)). The kernel is bounded on v≥0 and differs from 1_{v≤1} by at most exp(−(1−v)log X) on v≤1. Split at v=1−h with h=(log X)^{-1/2}. Away from the cutoff the error is ≤e^{-√log X}; in [1−h,1] its absolute value is at most one. Inequalities (4),(5) give uniformly

    |Z_X/E_X−F_P(1)| ≤ C (log X)^β [e^{-√log X} + (h+1/log X)/(1−h)] = o(1).

This proves the exact sharp integer sum version, with Re C_X bounded below and |C_X| bounded above. No exchange of a weak limit for a discontinuous cutoff is needed. We have proved the first claim of the theorem.

## 7. Holomorphic logarithm and uniform error

Each s_p has positive real part on the tube and so does C_X=Z_X/E_X for X≥X₀. Both admit their principal logarithms there. With integer X all factors s_p(0)=C_X(0)=1; hence their sum gives the specified logarithm of Z_X. The bounded positive-real-part region of C_X bounds log C_X uniformly. For large p, log s_p=(f_w(p)−1)/p+O(p^{-2}) uniformly; finitely many small p bounded by the local lower/upper bounds. Summing proves (1). Cauchy's formula on small polydisks in a thinner tube bounds every fixed derivative of the holomorphic O(1) remainder. The theorem follows.

## 8. Consequence: a two-way theorem, not a new independent flagship

Under unramified finite-place generalized Ramanujan for a unitary cuspidal GL_r representation π over Q, the complete symmetric local coefficients obey |λ(p^m)|≤d_r(p^m), so the theorem applies with a(p^m)=max(1,|λ(p^m)|²) (ramified primes assigned 1). Conversely, Round XXIII proves that the single-form tube for every finite R yields RP at all unramified finite p, by the classical Rankin–Selberg nonnegative anchor for real w∈[0,1], Montel and the local generating-function radius. Explicitly, in a fixed tube the normalized log Z/log X has bounded real part above from the Rankin–Selberg bound and polynomial growth, is zero in the limit on the easy real interval, and hence tends to zero throughout. For X=p^m select the noncancelling maximal-pole subsequence; positivity at high R forces 2R log_p max|α|≤1, and R→∞ and unitary central character give all moduli 1. This uses the same classical anchor as XXIII, not any recent preprint. Thus RMDT is **equivalent** to unramified finite-place Ramanujan in the stated class. Joint-RMDT is equivalent to the conjunction of individual assertions: axes give the forward direction; the uniform theorem gives the reverse. Neither statement settles ramified or infinite places, nor general groups.

This does not prove Ramanujan. It proves the extra analyticity under its local growth bounds, for arbitrary multiplicative weights, which may have no limiting prime distribution. It therefore closes the independent-flagship gate. The normalized logarithm has a further useful exact O(1) prime-statistical approximation (see joint-moment-geometry.md). The post-proof research value is that criterion, not a new independent millennium conjecture.

## 9. Primary literature firewall

The effective comparison estimates in Tenenbaum [1709.01315v13](https://arxiv.org/pdf/1709.01315) and [2507.10483v5](https://arxiv.org/pdf/2507.10483) are closely related; the latter's Theorems 1.1/1.2 require both a cumulative phase-defect bound (1.3) and a large-prime bound (1.4). For constant a(p)=4 and fixed nonzero small Im w, the discrepancy a(p)^Re w(1−cos(Im w log4)) is a positive constant: its harmonic sum grows like loglog X, so fixed ε cannot satisfy (1.3); shrinking ε cannot in general satisfy the terminal-smallness condition (1.4). This is only a limitation of direct application of those comparison hypotheses, not of the method or all their theorems. Parameter-uniform Selberg–Delange (e.g. [2010.12929v8](https://arxiv.org/abs/2010.12929), revised 2025) gives a more precise main term when a quantitative prime distribution exists. No such premise is needed for the theorem here. Earlier Hall/Halasz/Wirsing complex means and [2609.15937](https://arxiv.org/abs/2609.15937) on low moments of Hecke eigenvalue sums are related but address distinct hypotheses/objects. We do not claim the first uniform mean-value bound in this area; further priority audit is necessary. The proof here uses only convolution, elementary prime sums, finite probability measures, and complex analysis. Supporting finite identities do not formally certify the universal theorem.

### Independent check from an existing stronger mean-value estimate

Although Theorem 1.2 comparison hypotheses above do not apply directly, the *upper bound* in Tenenbaum 1709.01315v13 Theorem 1.1 does suffice when combined with a positive lower bound and elementary complex analysis. This is a second derivation and a priority caution. Let f=f_w, r=|f|, and V(s)=Σ_{p≤X} f(p)p^{-s}, P=Σ f(p)/p. Uniform polynomial prime-power growth verifies class M₁ (finite weighted sum of higher-power coefficients with (log p^m)²/p^m and bounded prime coefficients). For w close to the box write f(p)=A_p+i B_p with A_p≥c>0, |B_p|≤ε small. For α∈[1/log X,1], elementary ζ estimates give

    D=Σ_{p≤X} (1−cos(t log p))/p^{1+α}
      = log(1/α)−log|ζ(1+α+it)|+O(1).

The p>X tail is bounded by partial summation and α log X≥1; higher prime powers contribute O(1). For |t|≤1, ζ's Laurent expansion and compactness give D≥log⁺(|t|/α)−O(1), and splitting primes at exp(1/|t|) gives Σ|sin(t log p)|/p^{1+α}≤C+C log⁺(|t|/α). For |t|≥1, the elementary bound |ζ(1+α+it)|≪log(2+|t|) (truncate its series at N≈2+|t| with the usual integral remainder) gives D≥log(1/α)−loglog(2+|t|)−O(1), and the absolute sine sum is ≤log(1/α)+O(1). Thus taking ε≪c,

    Re V(1+α+it) ≤ Re V(1+α)+C+C log⁺log(2+|t|).

The weighted squared supremum H_T(α) of Tenenbaum (1.10) is ≪exp(Re V(1+α)), uniformly in T, since Σ_{k∈Z}(1+k²)^{-1}(log(3+|k|))^{2C}<∞. Also Re P−Re V(1+α)≥c log(α log X)−O(1). Integrating H_T(α)/α between 1/log X and 1 gives O(exp(Re P)). The extra assumption (1.13) that discards the last error term holds from r(p)≥c and Mertens. Choose T=(log X)^2 and narrow the tube so Σ_{p≤X}(r(p)−Re f(p))/p≤(1/4)loglog X+O(1). The remaining two errors in (1.12) are O(exp(Re P)). Hence the existing theorem supplies |Z_X(w)|≪exp(Re P)/log X≍|E_X(w)|. Here the local factors are uniformly nonzero as in Section 2. The real normalized lower bound from Sections 4–6 is elementary; alternatively it follows from Tenenbaum 2507.10483v5 Lemma 2.2 or the positive large-prime counting argument below. Cauchy estimates for the bounded holomorphic quotient followed by uniform continuity from the real segment give a thinner fixed tube with positive real part and the same conclusion. This cross-check uses Theorem 1.1 (upper estimate), not the two delicate phase-defect comparison conditions.

For the alternative real lower: for m≤X^{1/3}, primes in (X/(2m),X/m] exceed √X for large X, and all n=mp so formed are distinct by unique large prime factor. By the classical prime number theorem, uniformly for these m the number of primes is ≫X/(m log X), and f_u(p)≥1. Hence Z_X(u)≫(log X)^{-1}Σ_{m≤X^{1/3}}f_u(m)/m. Normalize the positive Euler factors Σ_{j≥0} f_u(p^j)/p^j for p≤X^η, choose η small, and regard the prime exponent draws as independent. The expected log product is ≤Cη log X+O(1) from polynomial prime-power bounds; Markov gives at least 1/2 probability of product≤X^{1/3}. Therefore the harmonic sum is ≥1/2 the product of these factors. Comparing to p≤X costs a constant only (η fixed, Mertens), yielding Z_X(u)≫E_X(u). This alternative is not needed in the elementary proof above.
