# The exceptional six-pole geometry and a dihedral extension barrier

## 1. The exact F64 family is a dihedral quotient

The preceding Round XXX exhaustively established that a native six-pole collapse over K=F64 exists on exactly three PGL₂ orbits, each yielding 20 normalized pole sets, and each residue/constant-parity kernel is one-dimensional over F₂. We now identify those three orbits by an explicit quotient and prove their trace collapse without enumerating field points. The argument uses the finite completeness certificate from Round XXX, not an unproved classification over larger fields.

Let A be an exceptional six-set. The number of ordered pole triples is 6·5·4=120; normalization to 0,1,∞ gives 20 different images. The fibers of this normalization map are precisely the projective stabilizer of A (there is a unique projectivity sending an ordered distinct triple to 0,1,∞). Hence |Stab(A)|=6. In characteristic two a projective linear transformation is either semisimple of odd order or unipotent of order two; in particular it cannot have order six. A group of order six with no element of order six is S₃.

Its order-three subgroup is split here because 3 divides 63: an eigenvalue ratio of order three belongs to K, and if the two eigenlines were conjugate over the quadratic extension that ratio would be sent to its inverse, impossible for a nontrivial K-rational cube root. Conjugate the order-three element to x↦ωx, where ω is a primitive cube root of unity. An involution conjugating it to its inverse exchanges 0 and ∞ and has the form x↦k/x. Rescaling x by a square root of k gives the standard action G=〈x↦ωx,x↦1/x〉. Its exceptional small orbits are exactly {0,∞} of size two and the cube roots of unity of size three: the latter are the three unique involution fixed points. Every other orbit is regular of size six. The six-set cannot be a union of the small orbits, so is a single regular orbit. In particular its six poles have the form

    A_t={x∈K× : J(x)=t},    J(x)=x³+x⁻³,    t≠0,

or equivalently are the roots of X⁶+tX³+1.

Let f be the rational sum of six simple-pole marks for A_t. The one-dimensional residue/constant-parity kernel implies that f∘g and f have the same nonzero residue vector for every g∈G; they therefore differ by a constant. This constant must vanish for an involution, because its fixed point lies outside A_t. Involutions generate G, so f is invariant. Invariants under rotation are rational functions of x³; inversion then reduces the field to K(J), since J has degree six and is fixed by all six group elements. Every other pole of a rational function of J would pull back to an additional pole of f; the poles over t must be simple because J'(x)=t/x on A_t is nonzero. Thus, after subtracting a constant, the only possible collapsed function is

    f(x)=c/(J(x)+t),    c≠0.                      (1)

Its residues at the six poles a are c a/t. This supplies an explicit quotient interpretation of the unique binary kernel.

## 2. Exact symbolic F64 collapse

Let H=F8⊂K. The nonzero image of x↦x³ is H×·μ₃, because K× is cyclic of order 63 and its cube image has order 21=7·3. The cubic T³+T²+1 has three roots t,t²,t⁴ in H. These are precisely the three nonzero w∈H satisfying Tr_H/F₂(1/w)=0; indeed t³=t²+1 yields t⁷=1 and Tr_H(1/t)=0, and the nonzero trace-zero subset has cardinality three. The elementary equation a²+w a+1=0 shows that the set of w=a+a⁻¹ with a∈H× is W={0,t,t²,t⁴}. In particular each nonzero t in this set is an actual J-value, so its six inverse images belong to K.

Take c=t in (1). At x=0 and ∞, f=0. Write x³=aζ with a∈H× and ζ∈μ₃. For ζ=1, J∈H and f∈H off the poles, so the absolute trace from K vanishes. For ζ≠1, ζ^8=ζ⁻¹ and ζ+ζ⁻¹=1. Put w=a+a⁻¹. Then J+J^8=w and J J^8=w²+1, so

    Tr_{K/H} f = tw/(w²+tw+t²+1).              (2)

At w=0,t,t²,t⁴ this equals respectively 0,t⁶,t⁶,t³. These are trace zero in H: Tr_H(t³)=Tr_H(t⁶)=Tr_H(t⁵)=0 (the inverse orbit of the three roots). None of the denominators in (2) vanishes at those four values. This proves exact zero absolute trace at every native good point, and all six residues are simply the pole values a themselves.

These three solutions are pairwise projectively inequivalent. Their stabilizers are the standard G by the earlier complete classification. Any projective equivalence would normalize G. Every automorphism of S₃ is inner, and its projective centralizer is trivial: commuting with the order-three scaling forces a scaling, then commuting with inversion forces its multiplier squared to be one, hence it is the identity. The normalizer is therefore exactly G, whose elements fix J, so t cannot change under projective equivalence. Field squaring cycles the three roots. Thus the three explicit models above realize and explain *all* of the exceptional F64 projective orbits. Their regular inverse-image sets are not contained in any projective F8 subline (the all-m quadratic-subline theorem requires at least seven poles). The new quotient is an exact geometric description, not a new proof of the previous finite completeness search.

## 3. A general negative theorem for invariant dihedral extensions

Let q=s², s=2^m≥64, K=F_q, H=F_s. Choose a sign and an odd divisor k≥3 of s+1 or s−1, and put r=(s±1)/k accordingly. Consider the regular dihedral orbit defined by

    J_r(x)=x^r+x⁻ʳ=t, t≠0,

where t lies in the J_r-image of K× (then there are exactly 2r poles). An invariant rational function with this simple-pole support must, as above, be c/(J_r+t)+e. We prove that no such function gives constant absolute trace on its native good domain for s≥64. Additive constants can be subtracted at x=0 or ∞. This rules out the direct invariant generalization of the F64 mechanism, including the tempting support 2(s±1)/3, but it does not rule out arbitrary noninvariant residue choices on these pole sets.

**Character-sum lemma.** Let g∈H(w) be a rational function with at most two simple poles over the algebraic closure, regular at infinity, at least one of its poles nonzero. For either ε∈{0,1}, g cannot have absolute trace zero at every nonzero w∈H where g is defined and Tr_H(1/w)=ε, if s≥64.

Proof. Write χ(z)=(-1)^Tr_H(z), D=H\({0}∪{rational poles of g}). If χ(g)=1 on the specified trace class, then exactly

    Σ_D χ(g) + (−1)^ε Σ_D χ(g+1/w)
      = |D| + (−1)^ε Σ_D χ(1/w).

The right side is at least s−6: |D|≥s−3 and Σ_{H×} χ(1/w)=−1, with at most two additional omissions. The nonzero simple pole of g persists in g+1/w, so both Artin–Schreier curves are geometrically connected. The first has at most two simple poles (genus at most one), the second at most three (genus at most two); ordinary Hasse–Weil, with the at most two extra deleted points 0 and infinity, bounds the absolute sum of the left side by 6√s+4. This is smaller than s−6 for s≥64. □

For the chosen r, the image of x↦x^r is the product of μ_k and the full complementary subgroup: H× when k divides s+1, or the norm-one subgroup μ_{s+1} when k divides s−1. The two factors have coprime orders, since s is even. On the branch x^r=a in the complementary subgroup alone, J_r=w=a+a⁻¹∈H. Its nonzero w-values are exactly the trace class Tr_H(1/w)=ε, with ε=0 for H× and ε=1 for μ_{s+1}. To see this, use the polynomial a²+w a+1: its roots lie in H if and only if the trace of 1/w² (equal to that of 1/w) is zero; otherwise they are quadratic conjugates of product one.

Suppose f=c/(J_r+t) has zero trace on the whole good domain. On this branch its relative trace to H is

    g(w)=c/(w+t)+c^s/(w+t^s).

This is in H(w), regular at infinity. If t∉H it has two distinct nonzero simple poles, and if t∈H but c∉H it has one nonzero simple pole. The lemma excludes both. Necessarily c,t∈H.

Choose ζ∈μ_k\{1}; then δ=ζ+ζ⁻¹∈H×. On the branch x^r=aζ in the complementary subgroup times ζ, the same w=a+a⁻¹ runs over the same trace class. Direct multiplication gives J_r+J_r^s=δw and J_r J_r^s=w²+δ². Thus the relative trace is

    g_ζ(w)=cδw/(w²+δtw+t²+δ²).

Since δt≠0, the denominator has distinct roots. Its only possible cancellation with the numerator is a root at zero when t=δ, and even then the other root is nonzero and simple. This satisfies every hypothesis of the lemma. Contradiction. □

The proof handles coefficients anywhere in K, not only the F64-looking ansatz c=t∈H. Its essential hypothesis is invariance. Arbitrary residue vectors on a regular orbit need not be invariant when the binary collapse kernel is multidimensional; no claim of exclusion is made without controlling that representation. The F64 uniqueness certificate is what forces invariance there.

## 4. Full arbitrary-residue kernel search in the test fields

The accompanying standard-library module `geometry_orbits.py` independently constructs all regular dihedral orbit divisors A_t for each odd divisor 3≤r<s/2 of q−1 in q=64,256,1024,4096. It computes the full binary kernel of all residue coordinates at those poles, not merely the invariant c/(J_r+t) subspace. For a finite-only pole divisor infinity is good and all proper rational marks vanish there, so the constant parity after subtracting additive constants must be zero. Packed integer trace-evaluation vectors are translated by exact XOR bit permutations. The constant-free binary kernel is computed over the full unpunctured affine domain, and all nonzero full-support vectors (if any) are checked by direct field arithmetic. A second independent quotient kernel evaluates c/(J_r+t) on every J-value except t. At the three exceptional F64 parameters each residue vector from this calculation agrees with the full rational function on its entire good finite domain.

| q | r | support 2r | regular orbits tested | nonzero general kernels |
|---:|---:|---:|---:|---:|
|64|3|6|10|3 (all dimension one)|
|256|3|6|42|0|
|256|5|10|25|0|
|1024|3|6|170|0|
|1024|11|22|46|0|
|4096|3|6|682|0|
|4096|5|10|409|0|
|4096|7|14|292|0|
|4096|9|18|227|0|
|4096|13|26|157|0|
|4096|15|30|136|0|
|4096|21|42|97|0|

All three F64 parameters t (and c=t) are 15,22,24 in the binary representation with modulus X⁶+X+1. They satisfy the cubic in §2. All remaining tested kernels are trivial. In particular q=256 has no six/ten-pole regular dihedral example and q=4096 has no 42-pole regular dihedral example even with arbitrary residues. This is exhaustive within the listed dihedral families: it is not an exhaustive search of arbitrary pole geometries over q=256 or q=4096. The scan includes some supports excluded already by the general native lower bound, as consistency checks. It does not test all finite fields or varying asymmetric/non-group orbits. The script reports 36,396 exact checks/counts (field-size/orbit accounting, exact full and invariant kernel computations, and direct witness identity checks), with JSON certificates of residues and dimensions. Run `python geometry_orbits.py --output geometry_orbits.json`.

## 5. Status and next attack

The precise F64 geometry is now explained by the split S₃ quotient, not a numerical collection of six poles. Its apparent extrapolation to support 2(s±1)/3 fails universally for invariant marks once s≥64, and full residue kernels of those actual test divisors also vanish. The next structural question is whether the general Hermitian evaluation kernel of a regular orbit contains a nontrivial group representation even when its invariant subspace is zero, and whether a genuinely asymmetric pole divisor can satisfy the semilinear low-degree constraints. This negative result strengthens the geometric red team; it is not a proof of the global parity minimum, of CFDA, or of circuit lower bounds. Standard facts used are ordinary finite-field cyclicity, elementary projective group theory (proved in the needed case), Artin–Schreier point counts and Hasse–Weil. No priority claim is made for those classical tools. The specific contributions are the F64 quotient identification, the explicit relative-trace construction, and its uniform invariant-extension obstruction.
