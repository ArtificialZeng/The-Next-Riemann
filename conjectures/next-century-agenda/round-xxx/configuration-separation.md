# Configuration-space separation: what uniform geometry adds, and what it cannot add automatically

The core law is unchanged: mutually distinct simple poles. The strongest unconditional new obstructions below either occur beyond the interior scale or after relaxing distinctness. They do not purport to refute CFDA inside its stated domain.

## 1. A fixed source and all marked configurations are different predicates

CFDA implies the single-configuration statement for binary-expansion poles with residues one. Conversely no argument that knows only the pseudorandomness of that one distribution and nothing about other configurations can logically transfer it to an arbitrary family of distributions: preserve that distribution at its label and replace another label by a point mass. This is a strict countermodel in the category of indexed sources, not in the actual Artin–Schreier family and not a ZFC independence proof. It also shows why the generic PRG consequences (range recognition, seed enumeration, OWF with efficient evaluation, and generic phase states with succinct lookup) are not by themselves a geometric anti-collapse theorem.

More sharply, even the natural geometric symmetries do not generate all configurations from one. The cross-ratio of four distinct labeled poles is invariant under $\mathrm{PGL}_2(K)$; relabeling gives at most six anharmonic transforms, and a field Frobenius automorphism adds at most $d$ choices. As $\lambda$ ranges over $K\setminus\{0,1\}$, for $q-2>6d$ there exist cross-ratios outside the orbit of any given one. Taking $N=4$ is already in the core for large $d$. Residues give further parameters. Thus the exact typed equivariances do not yield an automatic orbit reduction of the entire quantifier to a single binary configuration. A more sophisticated transfer theorem might exist; we have not disproved one.

A second intrinsic fact holds for short configurations. If a fixed $N$-bit word on a good domain of size $Q$ has $Q>2^N$, two distinct good keys $x,x'$ produce the same word. Pick a finite pole $a$ outside those keys and the old poles (or use another valid mark if necessary); the two values $1/(x-a)$ and $1/(x'-a)$ differ, using the value zero at infinity. Nondegeneracy of the field trace pairing supplies a nonzero residue $c$ with
$$
\operatorname{Tr}(c/(x-a))\ne\operatorname{Tr}(c/(x'-a)).
$$
The new coordinate is therefore not a deterministic function of the old word, even with unlimited computation. This does not treat the long-stretch regime where a fixed signature might be injective, but it rules out a blanket decoding-free factorization of all configurations through one short source.

## 2. Same actual pole set, full monodromy, opposite exact parity behavior

Let $q=s^2$, $H=\mathbb F_s$ for $s=2^m$, $m\ge2$. Choose $b\in H^\times$ of absolute trace zero. On the $s-1$ poles $a\in H^\times$, choose residues $ba$, so the marks are $f_a(x)=ba/(x-a)$. The weighted subfield identity (finite-field-audit.md) is
$$
\sum_{a\in H^\times}\frac{ba}{x-a}
=\frac{bx}{x^s+x}
=\frac b{x^{s-1}+1}.
$$
Its absolute trace vanishes at every good point, including $0,\infty$; for $x\notin H$ the relative trace to $H$ is $b$, of absolute trace zero. Hence the full parity mean is one.

Now modify just the residue at $a=1$ by adding $\delta$ with $\operatorname{Tr}_{K/\mathbb F_2}\delta=1$. Such a $\delta$ lies outside $H$ (every element of $H$ has absolute trace zero in the quadratic extension), so the new residue is nonzero. The simple poles are unchanged. Both configurations have full geometric elementary-abelian monodromy by simple-pole independence.

The full parity sign after modification equals the sign of $\operatorname{Tr}(\delta/(x-1))$, since the original parity is identically zero. The inversion $z=1/(x-1)$ maps the good domain bijectively to $(K\setminus H)\cup\{0,1\}$. As $\delta\notin H$, its relative trace to $H$ is nonzero; the additive character $z\mapsto(-1)^{\operatorname{Tr}_{K/\mathbb F_2}(\delta z)}$ is nontrivial both on $K$ and on $H$. Its sum over $K\setminus H$ is therefore zero. Its values at $0,1$ are $1,-1$, summing to zero. Consequently the modified full parity mean is **exactly zero**, compared with one before modification.

We have kept $q,N$, all pole locations, the conductor/genus of every nontrivial character, and the geometric monodromy unchanged; the actual arithmetic character trace has moved from complete collapse to perfect balance for this particular observable. This is a concrete separation of same-size geometric configurations, not merely a synthetic PRG example. It does **not** prove that the modified source is secure against all circuits, nor that an interior fixed source is secure while another interior source is not. Both examples are at $N=s-1$, outside the asymptotic core. It proves that forgetting residue data or treating monodromy as sufficient cannot be correct in a sharp-scale extension.

The identity also emphasizes why the all-configuration quantifier tests genuinely different Frobenius data, rather than repeated copies of one canonical distribution. The small-scale analogues in finite-field-audit.md report quantitative differences without claiming an asymptotic counterexample.

## 3. Distinct poles are essential even when all character classes stay independent

There is a more decisive nonlinear boundary in the **interior length and gate budget**, if one weakens the distinct-pole condition to just Artin–Schreier independence of the mark functions.

Let $K=\mathbb F_{2^d}$ with any fixed basis, and let $c_1,\dots,c_d$ be the trace-dual basis: the map $z\mapsto(\operatorname{Tr}(c_j z))_{j=1}^d$ is an invertible linear identification with $\mathbb F_2^d$. Such a basis exists by nondegeneracy of the trace pairing; the absolute trace map is nonzero, since the nonzero polynomial $\sum_{j=0}^{d-1}Z^{2^j}$ of degree $2^{d-1}<2^d$ cannot vanish at all field elements. Multiplication by a nonzero coefficient is a bijection, proving nondegeneracy.

Use two poles $a\ne b$ and **$d$ marks at each pole**, $c_j/(x-a)$ and $c_j/(x-b)$. All $2d$ Artin–Schreier classes are independent over $\mathbb F_2$ even over the algebraic closure: any nonzero combination has a simple pole, because a nonzero coefficient vector on either basis has a nonzero residue at that pole. So the simultaneous geometric monodromy is the full $(\mathbb Z/2)^{2d}$. In fact every nontrivial parity is a character of a rational function with one or two simple poles; its bias on the good domain is at most $(2\sqrt q+1)/(q-1)$ by Weil (or the exact one-pole genus-zero boundary estimate). Every individual parity is tiny.

Nevertheless the first $d$ coordinates recover $u=1/(x-a)$ exactly by linear algebra. The second recover $v=1/(x-b)$. For any finite good point,
$$
v=\frac{u}{1+(a-b)u}.
$$
At the included point at infinity both values are zero, and this identity still holds. In characteristic two the sign of $a-b$ is immaterial. A polynomial-size Boolean circuit interprets each block as a field element, checks that the denominator is nonzero, and tests the displayed equality by multiplication (no inversion is necessary). On the source it accepts with probability exactly one. Under uniform independent blocks, for each first value $u$ there is at most one acceptable second value $v$, and precisely one excluded value of $u$ (the zero denominator). Thus its uniform acceptance probability is $(q-1)/q^2$. The exact discrepancy is
$$
1-\frac{q-1}{q^2}.
$$

Here $N=2d\le2^{\sqrt d}$ and gate cost is polynomial in $d$, below $2^{d^{2/3}}$, for all sufficiently large $d$. The counterexample does **not** satisfy the distinct-pole axiom. It rules out a tempting enlargement to arbitrary geometrically independent simple-pole mark functions, including multiple residues per pole. It is much sharper than a duplicated-mark parity example because every individual character has small bias and the monodromy is full; only a nonlinear two-block test detects the relation. It is also an exact warning for related-key or phase-state extensions: one must retain the entire common pole exclusion and avoid reusing poles under a changed residue.

This shows specifically that cohomological character independence is not enough to control complexity-filtered discrepancy even at the desired scales. The geometric resource “one bit per distinct pole” is an essential additional condition. The actual source family and its collision rules must be part of the statement.

## 4. Formal anti-collapse verdict

- Phase-1 lower-bound and derandomization implications are generic PRG mechanisms; the additional OWF/average-case/PRS proofs in conditional-crypto.md are honest about the same issue.
- All-configuration CFDA yields a specific uniform multi-view oracle security theorem with Möbius-related keys and disjoint poles. It also supplies a uniform circuit–cohomology trace law with enormous actual absolute mass (super-weil.md). Generic fixed-output PRG existence by itself makes no claim about these particular geometric sources.
- The exact residue-modification pair and the full-monodromy repeated-pole nonlinear obstruction demonstrate that geometry, arithmetic Frobenius data, and observation complexity all participate; neither group dimension nor parity bias nor a single orbit can replace them.
- Literal non-equivalence of actual CFDA to a specific public-field inverse-generator cryptographic conjecture, or to a conjunction of classical complexity hypotheses, remains unresolved. The model-level separations are unconditional, but a true arithmetic implication might exploit additional particular properties of actual inverse-trace sources. Phase 3 must address this or retain a provisional/downgraded status. No eighth Master seat is awarded by this round.
