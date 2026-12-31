<!--
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-->
# Round LXXXVIII · Fair gap transport on finite posets

**Outcome A — refuted.** A five-element width-two poset satisfies exact balance and ordinary CPC. Yet no comparison can be made fair by uniformly reweighting the two sides while keeping CPC. This obstruction persists at every order ≥5. It does not refute either classical statement.

[Lean proof](../../../lean4_challenge/NextRiemannChallenge/CampaignXXXPhaseOne.lean) · [Priority and definitions](firewall.md) · [Census and replay](six-gate-audit.md) · [Build record](verification.txt)

**Independent priority stop, 31 December 2026 UTC.** The [December proof claim](https://hexagonmath.org/2612.02085v2) and [formal report](https://hexagonmath.org/2612.03278v1) supersede the roadmap for novelty purposes. We did not import the external log-concavity assumption or the externally compiled certificates. No fresh balance credit is available. The primary-source screen did not locate a general solution of ordinary CPC. This round does not nominate a benchmark.

## One common object

On the native finite set of monotone rank bijections, choose distinct p,q and give each word with p before q multiplicity u, every other word multiplicity v. Require positive integers u,v with max(u,v) ≤ 2 min(u,v). The resulting comparison must be fair. The candidate **FairGapTransport** asks for such an endpoint for every nonchain, with every gap table remaining cross-product stable along the entire segment from the uniform measure to this endpoint.

Precisely, write A and B for the two comparison counts, so uA=vB. Let J count extensions with x,y,z at positive successive gaps k,l and p before q; J′ uses the reverse comparison. For every r,s≥0 integral, not both zero, form

    T(k,l) = (r+s·u) J(k,l) + (r+s·v) J′(k,l).

For every ordered distinct triple, demand T₀₀T₁₁ ≤ T₁₀T₀₁ where subscripts increment k,l. The two levels preserve the uniform conditional distribution on each comparison side. Positive common factors cancel, so integer rays encode all rational mixtures, including endpoints. This tests stability of a change of measure, not signed gaps or simultaneous independent witnesses.

* **Balance:** uA=vB gives A≤2B and B≤2A. As A+B is the entire population, this is precisely the inclusive interval. The sharp 2+1 example requires the full factor two. At orders ≤4 the diagonal large-gap corner is empty, so no further constraint arises.
* **CPC:** r=1,s=0 gives the original table. Total orders, including the empty order, are handled separately by uniqueness. The projections are proved without the refutation. Universal nonemptiness, exact rank-word enumeration and projections are kernel results; no decimal probabilities enter the definitions.

## Where the segment breaks

Hinge has chains a<d and b<c<e, with b<d and a<e. Its eight words are

    abcde  abced  abdce  bacde  baced  badce  bcade  bcaed

The only factor-two candidates up to reversal are (a,b) and (d,e), with splits 3:5 and 5:3. Mark (a,d,e) and (b,a,d), respectively. At k=l=1 both ordinary tables in order 00,10,01,11 are (1,1,1,1), both fair tables (3,3,3,5). Every genuine move along the ray loses: the off-diagonal product minus the diagonal product is −2s(r+3s). This is already the first, classically proved ordinary square.

**Stronger than these two checks:** hinge_exposure handles every positive minority comparison, including the 2:6 splits. There is a tight singleton square whose only minority word is on the diagonal. Boosting the minority multiplicity from v to u>v changes the comparison of products to uv versus v². No equal split exists. Thus hinge_no_fair_endpoint rules out even arbitrary distortion and no interpolation requirement. The unrestricted ordinary checks are separated in hinge_separates. The ordinal-sum equivalence padLinExtEquiv88 appends a rigid chain. All new comparisons are forced, and all old ranks and joint counts persist. The kernel proves failure in every cardinality ≥5, not a general preservation theorem for CPC under ordinal sums.

**Control:** duplicating just abcde and abced changes the a-before-b split to 5:5. The resulting segment preserves every positive-gap inequality (bonus_fair, hinge_coefficients, hinge_bonus_stable), by coefficientwise checks of the uniform, mixed and bonus terms. It breaks conditional uniformity within the three-word side. The example therefore diagnoses a specific failure of the two-level model, not an impossibility theorem for arbitrary reweighting. No alternative law is proposed.

The census found 716 failures among 2,443 nonchains through order seven. The width-two example is not one of the signed-gap objections substituted under a new label: luke_separation separately certifies a published adjacent-inequality failure while the ordinary inequality holds. Future work on ordinary CPC should distinguish unweighted extension counts from the behavior of equality cases under conditioning.
