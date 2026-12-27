# Proper monodromy and nonzero mixed residues with independent primal prime flags

**Phase 3, Deliverable 3.** Two actual prime-polynomial families over finite fields exhibit proper conditional monodromy and a surviving invariant tensor. The second keeps the two primal irreducibility flags independent, so the nonzero mixed residue cannot be dismissed as a repeated primal event. Both are fixed-characteristic, growing-field results. Neither is asserted to be an integer affine counterexample.

## 1. Generic quadratic translated sites

Fix p>3, k=algebraic closure of F_p, q=p^a. Over the coefficient plane take F(T)=T²+uT+v and G(T)=F(T−1). To each root x attach Y³−Y−(x^p−x), the same fixed rank-two finite-image standard S3 character on the T-line. Exclude all branch loci and any equal polynomials (G−F has nonzero T coefficient, since p>3, so they are always distinct). The generic root field of F is k(x₁,x₂) over k(u,v), where u=−x₁−x₂,v=x₁x₂, root group C₂.

The cubic Y³−Y−V over k(V) has Galois group S3: the map V=Y³−Y has degree 3, hence irreducible polynomial, and its discriminant 4−27V² has simple zeros and is nonsquare. Pull back by V=x^p−x. The degree-p field extension is coprime to 6, so its intersection with the cubic splitting field is trivial; the pulled-back group remains S3. Finite branch points x^p−x=±√(4/27) are simple (derivative −1); inertia is a transposition by the simple double root. Over k(x₁,x₂), the splitting fields attached to the two roots are independent: at a vertical divisor x₁=c for such a branch point, the first cover has transposition inertia, the second unramified (x₂ remains generic). Any nontrivial quotient of S3 has nontrivial transposition image because transpositions normally generate the whole S3. The intersection of the two Galois fields must therefore be trivial. The full splitting field over the coefficient plane has kernel S3² and quotient C₂, and embeds in the wreath group W=S3 wr C₂, hence equals W by order. Its arithmetic group is also contained in W and contains the geometric W, so the cover is regular (no constant-field quotient).

Translation from F to G sends roots x_i→x_i+1. In characteristic p, (x_i+1)^p−(x_i+1)=x_i^p−x_i. The corresponding attached cubics literally coincide, and the two root permutations are the same in these canonical labels. The actual joint group is diag(W)⊂W×W, a computed proper subgroup, not chosen from desired statistics.

Conditional on F irreducible, the root permutation is the swap; in a uniform wreath-group element with swap as root permutation, the two S3 fiber coordinates are independent uniform. The Frobenius around the length-two root cycle is their product and is uniform S3. The standard real character has values 2,0,−1 on identity, transpositions, three-cycles respectively; its mean is 0 and its square mean equals 1. Translation preserves the prime polynomial's irreducibility and the attached mark, so the conditional joint trace moment is 1, not zero. Chebotarev gives coefficient counts q² times the class probabilities with error O_p(q^{3/2}) (geometrically connected finite étale cover of the plane minus branches; twisted covers have q²+O_p(q^{3/2}) points by Lang–Weil; divide each class twist count by its centralizer). The number with both prime is q²/2+O(q^{3/2}), and the conditional marked mixed moment tends to 1. This example has genuinely distinct polynomial sites but **coincident primal flags**. The next is stronger.

## 2. Independent primal flags yet diagonal nonabelian marks

Work in characteristic p=29, k=algebraic closure, q=29^a. Set r(T)=T⁵−5T and vary U∈F_q. The two monic distinct prime sites are

    F₀(T)=r(T)−U,    F₁(T)=r(T)−U−1.

At any prime polynomial F of degree d, the fixed mark on the T-line is the standard S3 character of the cubic cover

    C_T(Y): Y³−Y−(r(T)^29−r(T)),

evaluated via degree-d residue Frobenius at a root. This is a fixed finite-image rank-two Artin mark, not a weighting fitted to U. Its geometric group over k(T) is S3: the base cover Y³−Y−(U^29−U) has full S3 by degree29 pullback as in §1, and the additional pullback via r(T) has degree5 coprime to 6, preserving the Galois group.

### Independent primal monodromy

The map U=r(T) is irreducible of degree5 (field extension k(T)/k(r(T))), and the place at infinity totally ramified, tame with inertia a 5-cycle. Its derivative 5(T⁴−1) has four simple roots θ⁴=1 and distinct critical values −4θ; above each value exactly one simple ramification of index2 yields transposition inertia. In a group containing 5-cycle c and transposition (i,j), the conjugates c^l(i,j)c^{−l} generate transpositions along a connected graph on 5 vertices: the distance j−i on a cyclic indexing is nonzero and coprime to 5. Transpositions of a connected graph generate S5, proving full geometric S5. For F₁ the branch calculation is shifted by −1. In F29, √−1=±12 and critical values B={4,10,19,25}; direct subtraction gives B∩(B−1)=∅.

Let K(U) be the base cubic splitting cover Y³−Y−(U^29−U) over k(U). Its group is S3. Its 58 finite branch points satisfy U^29−U=±√(4/27) and lie outside F29, because U^29−U=0 in F29. Thus their set is disjoint from both quintic branch sets. Tameness of each Galois cover follows from its group order being prime to 29. Two normal Galois extensions with disjoint finite branch sets intersect in an extension unramified at every finite place and at most tamely ramified at infinity. Such a cover of P¹ is trivial: for degree n>1, Riemann–Hurwitz gives 2g−2≤−2n+(n−1)=−n−1<−2. Consequently the two quintic Galois closures are linearly disjoint, with group S5². Its compositum has finite branch locus contained in B∪(B−1), disjoint from the cubic base cover, so the same argument gives the full base compositum group

    G=S5×S5×S3.

All geometric factors are full; the arithmetic group is contained in the indicated product and contains it geometrically, so equal and regular. This proves independence of primal root permutations and of the *one* shared cubic base element. It does not impose product independence on two artificially duplicated copies of that shared element.

### Exact diagonal coupling of the marks

At an unramified specialization with F_i irreducible, a root θ_i∈F_{q^5} satisfies r(θ_i)=U+i. Since i∈F29, r(θ_i)^29−r(θ_i)=U^29−U, independent of i. Thus the cubic field at either prime-polynomial root is the same specialization of the base cubic after extension of constants from F_q to F_{q^5}. If its q-Frobenius is g∈S3, the q^5-Frobenius is g^5. Fifth powers preserve every S3 conjugacy class (identity fixed, transpositions odd power, 3-cycles inverted); in particular trρ(g^5)=trρ(g) for every character ρ. Within either single-site labelled-root group, the five attached cubic factors are identical, so its actual group is S5×diag(S3) (isomorphic to S5×S3), a subgroup of S3 wr S5. Across two sites, the actual group is (S5×S5)×diag(S3), a proper subgroup even of the product of those two **actual** single-site groups. The projection to the two primal groups is all of S5².

The conditional irreducibility flags are each 5-cycle events, probability 24/120=1/5, and joint probability 1/25. Given both such flags, the shared cubic g is uniform S3 by the exact independent base group. For the standard character trρ, the diagonal joint law is (2,2) with probability 1/6, (0,0) with probability 1/2, (−1,−1) with probability 1/3. Consequently, in the q→∞ limit through powers of 29,

    E[trρ_0]=E[trρ_1]=0,    E[trρ_0 trρ_1]=1.

For arbitrary irreducible characters ρ,τ of S3, the conditional mixed average is dim Hom_{S3}(ρ^∨,τ) by orthogonality (fifth powering preserves classes). This is exactly the trace of the Haar invariant projector for the diagonal S3 acting on V_ρ⊗V_τ, in particular dimension one for standard × standard. It also shows why the proposed implication 'H proper ⇒ P_H nonzero for every representation' is false: unrelated irreps give zero here. The invariant tensor, rather than subgroup properness alone, is the operative criterion.

### Error and an explicit genus check

The regular Galois cover has degree |G|=120²·6=86400 and 66 finite branch points, all inertia order2. At infinity each quintic has e=5, and the cubic base has e=3 from the Newton polygon of Y³−Y−(U^29−U) at the pole of U (the leading slope forces valuation −29/3). Tame inertia in the product cover is cyclic and projects to all these inertia groups, so has order lcm(5,5,3)=15. Riemann–Hurwitz gives 2g−2=86400(−2+66/2+14/15)=2,759,040, g=1,379,521. This is large but fixed independent of q. For each conjugacy class, twist the regular cover by a representative g; F_q-points on the twist correspond to points on the geometric cover satisfying Frobenius_q(y)=g·y. Over each eligible unramified base point there are |C_G(g)| points satisfying this relation. Hasse–Weil on the twist bounds the total q+O_G(√q); removing finitely many branch fibers and dividing by centralizer size gives q |[g]|/|G|+O_G(√q). Equivalently use [Meagher's finite-field Chebotarev proof](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/simple-proof-of-chebotarevs-density-theorem-over-finite-fields/72DECC8EB5E120B1218B4A3AC4129C62). Hence joint primes count q/25+O(√q), and joint marks have the stated probabilities with errors O(q^−1/2); the constants are fixed but may be large. This is a restricted one-parameter family of degree-five polynomials, not the full monic degree-five average; both flags nevertheless have genuinely independent primal monodromies.

## 3. Exact small-field computation

The companion Python/NumPy script uses only exact finite-field arithmetic (integer encodings and multiplication tables, no floating estimation). For q=29,29²,29³, construct F29, F29[z]/(z²−2), F29[z]/(z³−z−1) respectively; check irreducibility of the defining extension polynomial by absence of roots. Enumerate R5(u)=# {x:r(x)=u}, R3(c)=#{y:y³−y=c}. For the degree-five polynomial F_u, irreducibility is equivalent to R5(u)=0 and T^{q^5}≡T mod F_u: the latter requires squarefree factors of degrees dividing the prime 5, and absence of linear factors forces a single degree-five factor. Compute exact modular powers and classify both flags. The unramified cubic mark at c=u^29−u is its number of F_q-roots minus one; exclude 4−27c²=0. Power-five preserves that trace, as proved above.

| q | each prime flag | both prime, mark unramified | trace 2 | trace 0 | trace −1 |
|---:|---:|---:|---:|---:|---:|
|29|4|1|1|0|0|
|841|128|31|23|0|8|
|24389|4948|1033|121|546|366|

At q=29² the AS image lies in the trace-zero line; in particular special small-field restrictions yield no transpositions in this census, not a contradiction to the asymptotic. The observed joint mixed second moment at 24389 is 850/1033. These finite exact calculations are calibrations, not a proof of the q-limit, which follows from the monodromy proof. Together with Round XXVII's full-wreath **independent** marks at F,F+1 quadratic sites, the two proper-subgroup regimes here substantiate the projection rule in both its zero and nonzero cases. No implication to the true integer mixed conjecture follows merely from these finite-field models.
