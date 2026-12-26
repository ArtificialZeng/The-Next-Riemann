# Exceptional-Null Height–Curve Duality (EHCD)

**Origin:** Original precise conjecture: identify the arithmetic b-height directions without exceptional concentration with the closed very-free curve direction cone, over one finite number-field extension. **Status:** speculative S*/SSS*-track research target, not established SSS or SSS+. The arithmetic consequence is the rationally connected case of the potential-density problem (a core subproblem of Campana's specialness program); it follows by a self-contained reduction, using established geometry rather than an unverified December 2026 preprint. We do not claim a solution or that the conjecture implies all of Campana's conjecture.

## 1. The intrinsic b-height object

Let $X/k$ be smooth, projective, geometrically integral, positive-dimensional and geometrically rationally connected over a number field, and fix an ample divisor $H$. We work over a fixed algebraic closure $\bar k$; use absolute logarithmic Weil heights. Write $N^1(X)=N^1(X_{\bar k})_{\mathbb R}$ for real numerical divisor classes and $N_1(X)=N^1(X)^*$ for numerical curve functionals. All finitely many divisor representatives of a chosen rational basis descend to a finite extension; a replacement of Weil heights by boundedly different heights does not affect normalized limits.

For a finite extension $L/k$, call a sequence $P_j\in X(L)$ **generic** if every proper closed subvariety of $X_{\bar k}$ contains only finitely many terms. Require $h_H(P_j)\to+\infty$. Its height direction, when it exists, is the functional
$$
\gamma(D)=\lim_{j\to\infty}\frac{h_D(P_j)}{h_H(P_j)}\quad(D\in N^1(X)).
$$
This is well-defined on numerical classes: for a numerically trivial rational divisor $D$, both $\varepsilon H+D$ and $\varepsilon H-D$ are ample for each positive rational $\varepsilon$. Heights of ample rational divisors are bounded below, giving $|h_D|\le\varepsilon h_H+O_\varepsilon(1)$; letting $\varepsilon\downarrow0$ proves that the normalized contribution is zero. Linearity follows from the height machine and extends from a basis. The same ampleness argument for $M H\pm D$, with $M$ sufficiently large, proves boundedness of the vector of normalized heights.

Now take *every* smooth projective birational morphism $\pi:Y\to X_{\bar k}$ and every $\pi$-exceptional prime divisor $E$. Since the target is smooth and the morphism birational, it is an isomorphism outside a closed subset of codimension at least two of the target. The generic sequence lifts eventually uniquely to $P_{j,Y}$ on this open set. Its lifts and the height of $E$ can be evaluated over a finite compositum depending on the model and $L$; absolute heights keep the normalization unchanged. Call the sequence **exceptional-null** if
$$
\lim_{j\to\infty}\frac{h_E(P_{j,Y})}{h_H(P_j)}=0
\quad\text{for every such }(Y,E).
$$
The tests are relative to the given base model, not to a selected list of blowup centers. A large height of a blowup exceptional divisor is precisely a possible arithmetic concentration (including generalized gcd and proximity) at a higher-codimension center. This condition removes that source of directional ambiguity. It does not remove all concentration along actual divisors of $X$, which is part of the distinction from equidistribution problems.

If $\gamma$ exists for such a sequence, then every divisor $D_Y$ on every model has a normalized height limit given by
$$
\gamma_Y(D_Y)=\gamma(\pi_*D_Y).
$$
Indeed $D_Y-\pi^*\pi_*D_Y$ is exceptional as a divisor on the smooth models, and its height is negligible by the condition. Heights of numerically trivial divisors on $Y$ are negligible relative to the pullback ample height from $X$ along these sequences: an ample height on $Y$ is $O(h_H+1)$ on the birational open by the polynomial height upper bound for the fixed rational inverse map, and apply the earlier numerical-triviality estimate there. Thus the displayed system is well-defined on numerical divisor spaces of the models. It is compatible by pushforward on further models. In other words, these are a canonical class of normalized **b-height functionals**, vanishing on every exceptional direction above $X$, and not simply height magnitudes for one polarization.

Let $\mathscr A^0_L(X,H)$ be the set of such limiting systems, with base component $\gamma$; no convexification, averaging over fields, or increasing degree bound with $j$ is permitted. We identify the systems with their base components in statements where this is convenient.

## 2. The geometric comparison object and the single law

A morphism $f:\mathbb P^1_{\bar k}\to X_{\bar k}$ is very free if $f^*T_X$ is ample. It gives the numerical curve direction $\gamma_f=f_*[\mathbb P^1]$; this is not restricted to embedded images. Put
$$
\mathscr V(X,H)=
\overline{\Big\{\frac{\gamma_f}{H\cdot\gamma_f}: f\ {\rm very\ free}\Big\}}
\subseteq N_1(X).
$$
In mixed dimensions this is the normalized closed very-free curve cone, as justified below. For a general deformation of a very free map, its image avoids any fixed codimension-at-least-two center: the evaluation map of the very-free locus of the Hom scheme is smooth, since $H^1(f^*T_X(-p))=0$ for each $p\in\mathbb P^1$. The inverse image of a codimension-two closed subset in the product parameter space with $\mathbb P^1$ has codimension at least two, and its projection to the parameter space is a proper closed subset (dimension drops by at least one, and the curve is proper). Thus the class has a natural exceptional-null lift to each model: the strict lift of a general such curve is disjoint from its exceptional divisors, and intersects $D_Y$ by $(\pi_*D_Y)\cdot\gamma_f$. This determines the compatible system $\gamma_{f,Y}$ on every model; its limits give the systems associated with $\mathscr V$. No one curve is required to avoid the uncountable union of all centers, and the countable tests will be imposed by sequences rather than simultaneous avoidance.

**Conjecture (EHCD).** For every such geometrically rationally connected $X/k$ there exists **one finite extension $L/k$** for which, as normalized compatible b-height functionals over all smooth projective birational models of $X_{\bar k}$,
$$
\boxed{\quad \mathscr A^0_L(X,H)=\mathscr V(X,H).\quad}
$$

Equivalently, the raw nonconcentrating arithmetic height direction spectrum over this single field equals the exceptional-null lift of the very-free curve cone, without taking a convex hull of the arithmetic spectrum. The polarization $H$ only chooses a cross-section of the rays: replacing it by another ample $H'$ divides both by their positive value on $H'$. Indeed every normalized functional considered is nonnegative on effective divisors, and $H'-\eta H$ is ample for sufficiently small $\eta>0$, so the value on $H'$ is bounded below by $\eta$. No new field is allowed for different directions or blowups.

The conjecture is **relative to the smooth base model**, not a claim that throwing away exceptional directions commutes with arbitrary blowdowns. It is a comparison between the intrinsic rational-curve geometry and the full height-plus-proximity boundary of rational points. The naive all-movable-cone version (even for rational surfaces) has an obstruction from Vojta; see §5 and the audit. The naive unrestricted b-height version has an unconditional counterexample in §5. Those are why the more specific geometric and arithmetic objects are used.

### 2.1 Unconditional structure of the objects

* $\mathscr A^0_L$ is a compact (possibly empty) subset of the normalized dual of the pseudoeffective divisor cone. For an effective divisor the height is bounded below outside its support, and genericity eventually avoids it; positivity for limits extends by continuity to the pseudoeffective cone. Boundedness was established in §1. Closedness is by a diagonal choice: the set of proper closed subvarieties and all smooth birational test models over the countable field $\bar k$, and their exceptional divisors, are countable. For a sequence of converging direction limits, select a single point from each realizing generic sequence which avoids the first $j$ closed sets, has height at least $j$, realizes the first $j$ exceptional tests within $1/j$, and approximates the target height vector on a fixed basis within $1/j$. The resulting sequence is generic and exceptional-null, with the desired limit. It uses the common field $L$, not a varying extension.
* The normalized very-free cone also lies in the dual pseudoeffective cone, since very free curves move and can avoid containment in any effective divisor. Its curves have $-K_X\cdot\gamma_f>0$, so the closed cone automatically satisfies $K_X\cdot\gamma\le0$. It is nonempty by the standard very-free-curve characterization of geometrically rationally connected smooth projective varieties in characteristic zero (Kollár–Miyaoka–Mori).
* Its closure is convex. Given two very free maps, deform them to meet at a general point (dominant smooth evaluations). Attach the two rational components there and smooth the nodal map. The deformation-theoretic obstruction $H^1$ of the pulled-back tangent bundle on the nodal source vanishes by the normalization exact sequence and the surjective evaluations at the node. The same holds after twisting by one marked smooth point on each component: $H^1(f_i^*T_X(-p_i-q_i))=0$ since all summands on $\mathbb P^1$ have degree at least one, where $q_i$ is the attachment point. The standard smoothing theorem for free maps and semicontinuity of this vanishing in the smoothing yield a very free map of the sum class (on the smooth rational fiber $H^1(f^*T_X(-2))=0$ is exactly very freeness). Precomposing with a finite self-map of $\mathbb P^1$ gives positive integral multiples of a very free class and remains very free. Hence rational directions in the conic span are approximable by very free maps, and closure gives the normalized convex cone. This uses the classical smoothing/deformation theory of free curves, not potential density.
* **Naturality.** For a smooth surjective morphism $g:X\to Z$ between smooth projective geometrically RC varieties, when the functional has positive value on $g^*H_Z$, pushforward acts by $\gamma_Z(D)=\gamma_X(g^*D)/\gamma_X(g^*H_Z)$. On arithmetic sequences the image remains generic and its normalizing height grows. For a smooth birational model $Z'\to Z$, base change by $g$ gives a smooth projective birational model of $X$ (take the component dominating $X$, or use flatness and the dense isomorphism locus); pullbacks of exceptional divisors are exceptional, since the inverse image of a codimension-at-least-two center under a smooth morphism has codimension at least two. The exceptional tests descend via height functoriality. On the geometric side a very free map has very free nonconstant composite whenever the base has positive dimension: the smooth differential gives a vector bundle quotient of an ample bundle, so the target pullback is ample. Then use continuity on the normalized slice where the denominator stays positive. We make no corresponding general claim for arbitrary non-flat rational maps.

These are actual exact object properties and a functorial slope map, not definitions of density rewritten in different words. The arithmetic set need not be convex a priori; a positive answer predicts its equality with the convex geometrical cone over a single field.

## 3. Self-contained conditional consequence

**Theorem.** If EHCD holds for all geometrically rationally connected smooth projective varieties over number fields, then every such variety has potentially Zariski-dense rational points. In particular it resolves the rationally connected part of the potential-density question in Campana's specialness program.

**Proof.** For each such $X/k$ of positive dimension there exists a very free map on $X_{\bar k}$ by the standard characteristic-zero rational-connectedness characterization. Its nonzero numerical class has positive intersection with the fixed ample $H$, so $\mathscr V(X,H)\ne\varnothing$. Equality in EHCD supplies a finite $L/k$ and an element of $\mathscr A^0_L$. By its definition there is a generic sequence of $L$-rational points. If $X(L)$ were contained in a proper closed subvariety of $X_{\bar k}$, every term would lie in it, contrary to genericity. Its Zariski closure is therefore $X$. Zero-dimensional geometrically integral varieties are trivial after a finite extension. QED.

This requires no conjectural inequality or recent external preprint. It uses only the established existence of very free curves in the geometrically RC setting. It does not assert Campana's full conjecture for varieties of Kodaira dimension zero or other special varieties, and it does not assert Vojta. Potential density alone gives a generic sequence, not the specified slopes, exceptional-null condition, convexity, or a common field realizing every directional functional. We have not proved logical nonequivalence of the two open assertions in the RC category; the additional content is the explicit simultaneous directional statement.

## 4. Two nondegenerate exact models (unconditional, including every fixed blowup test)

First record a realization lemma useful for both models.

**Lemma.** Suppose there is a finite field $L/k$ such that for every direction in a dense subset of $\mathscr V(X,H)$ there are $L$-defined very free maps of that direction whose parameter evaluations allow avoiding finitely many codimension-at-least-two closed subsets and avoiding containment in finitely many proper closed subsets of $X_{\bar k}$. Then $\mathscr V(X,H)\subseteq\mathscr A^0_L(X,H)$.

**Proof.** Fix a desired direction and approximate it by a sequence of such directions $\gamma_j$. For each $j$, enumerate and avoid the first $j$ exceptional centers and the first $j$ proper subvarieties (for the latter, require that the chosen curve is not contained in any of them). Choose a map $f_j:\mathbb P^1_L\to X_L$ of that direction. It lifts to each of the first $j$ birational models because it avoids their centers. The pullback of every exceptional divisor on these models is the zero divisor, hence its height along this curve is $O(1)$, with a constant depending on the map and model, which is harmless here. For any fixed divisor on the base,
$$
h_D(f_j(t))=(D\cdot\gamma_{f_j})h_{\mathbb P^1}(t)+O_{D,j}(1).
$$
The analogous expression holds for $H$ with a strictly positive degree. This is height functoriality for the fixed morphism, and the height of a degree-$a$ line bundle on $\mathbb P^1$ is $a h_{\mathbb P^1}+O(1)$. For each $j$ choose $t_j\in\mathbb P^1(L)$ of sufficiently large height that the first $j$ exceptional ratios have absolute values at most $1/j$, base ratios on the finite basis approximate $\gamma_j$ within $1/j$, and $h_H(f_j(t_j))\ge j$. Avoid the finitely many inverse images of the forbidden proper closed subsets. Existence follows from the unbounded heights of $\mathbb P^1(L)$. This yields the required generic exceptional-null sequence over the same $L$; no uniform constants for varying $j$ are needed. QED.

### 4.1 Products of projective lines, every rational direction and every boundary ray

Let $X=(\mathbb P^1)^m$, $m\ge2$, over any number field. The divisor classes $D_i$ pulled back from the factors form a basis; the effective cone is the nonnegative orthant (a nonzero section of $\mathcal O(d_1,\dots,d_m)$ exists only if all $d_i\ge0$). For a product ample $H=\sum_i h_iD_i$ ($h_i>0$), its normalized dual is the simplex $\{\gamma_i\ge0,\ \sum_i h_i\gamma_i=1\}$. A map of factor degrees $a_i\in\mathbb Z_{\ge1}$ is very free since its tangent pullback splits as $\bigoplus_i\mathcal O(2a_i)$. Such degree vectors after normalization are dense in the simplex, including its boundary.

The parameter spaces for these maps are open subsets of products of spaces of pairs of homogeneous forms without a common zero. In particular they have $k$-points Zariski dense even geometrically. Evaluation at a point is smooth (also by independent evaluation of the coefficients in each pair). For any finite lists of test centers of codimension at least two, and other proper subsets to avoid containment, the incidence argument of §2 produces a nonempty algebraic open subset of that parameter space. It contains a $k$-rational parameter: an infinite subfield's affine grid is Zariski dense over its algebraic closure (use induction on the number of variables for a nonzero polynomial). Therefore these maps satisfy the lemma over $L=k$ for all directions. The reverse inclusion follows from nonnegativity on the effective cone, already proved for arithmetic sequences. Consequently
$$
\mathscr A^0_k((\mathbb P^1)^m,H)=\mathscr V((\mathbb P^1)^m,H)
=\{\gamma_i\ge0,\ \sum_i h_i\gamma_i=1\}
$$
as base components and hence as exceptional-null b-functionals. This is a whole continuum of exact asymptotic ratios, not only density.

### 4.2 Every split Hirzebruch surface: nontrivial negative section and all inverse-model tests

Let $X=\mathbb F_e=\mathbb P_{\mathbb P^1}(\mathcal O\oplus\mathcal O(e))$, the projectivization of one-dimensional quotients, $e\ge1$, over $k$. Write $F$ for a fiber class, $\zeta=\mathcal O_{\mathbb P(\mathcal O\oplus\mathcal O(e))}(1)$, and $S=\zeta-eF$ for the negative section divisor. Then $S^2=-e,\ F^2=0,\ S\cdot F=1,\ \zeta=S+eF$. The effective divisor cone is generated by $S,F$: for an irreducible curve other than $S$, intersect with $F$ and $S$ to get nonnegative intersection numbers, which make both coefficients in its $S,F$ expression nonnegative; $S,F$ themselves are effective. Take any ample $H=h_S S+h_F F$, with $h_S>0,\ h_F>eh_S$.

For any integers $a,s\ge1$ set $b=ea+s$. Choose a map $g:\mathbb P^1\to\mathbb P^1$ of degree $a$ represented by a pair of degree-$a$ forms without common zero. Choose a surjective quotient
$$
\mathcal O\oplus\mathcal O(ea)\ \twoheadrightarrow\ \mathcal O(b)
$$
represented by a pair of sections of $\mathcal O(b)$ and $\mathcal O(s)$ without common zero. This defines $f:\mathbb P^1\to X$ above $g$. The degree calculations are
$$
F\cdot\gamma_f=a,\qquad S\cdot\gamma_f=s,\qquad \zeta\cdot\gamma_f=b.
$$
The relative tangent bundle restricted to the map is $\operatorname{Hom}(\ker,\mathcal O(b))=\mathcal O(2b-ea)$. The tangent sequence is an extension of $\mathcal O(2a)$ by $\mathcal O(2b-ea)$; both have positive degree, so the extension is ample (a quotient line bundle of nonpositive degree would have no nonzero map from either factor), hence $f$ is very free. The positive pairs $(s,a)$ approximate all normalized rays in the dual effective cone, including its two boundary rays.

These maps have an explicit rational parameter space: the open product of coefficient spaces of the two base forms and the two quotient sections, with the two noncommon-zero conditions. It is nonempty, for example use the pure powers of opposing homogeneous coordinates. Evaluation $(g,\text{sections},t)\mapsto f(t)$ is smooth: locally trivialize $\mathcal O(e)$ over a base affine chart, evaluate the base pair and quotient pair at $t$, which are independent surjective linear evaluations on their separate coefficient spaces, and take the two nonzero projective ratios (the local frame change is invertible). Thus codimension-two center avoidance and avoiding containment in a proper subset are nonempty open conditions in these rational parameter spaces exactly as in §4.1. Rational points are geometrically dense there. Apply the realization lemma over $k$ for every pair $a,s$. The reverse inclusion again follows from positivity on effective divisors. Hence
$$
\mathscr A^0_k(\mathbb F_e,H)=\mathscr V(\mathbb F_e,H)
=\{(s,a)\in\mathbb R_{\ge0}^2:h_Ss+h_Fa=1\}.
$$
In particular the negative section causes a nontrivial slope constraint (it is not just two independent factor degrees), and the equality controls exceptional concentration over *all* smooth birational models, not only these two divisor heights.

A concrete direct height calibration uses $H=\zeta+F=S+(e+1)F$ and the base point $[p:1]$ with quotient coordinate $[u:1]$ in the induced integral frame. Global sections of $\zeta$ give projective coordinates $[u:p^e:p^{e-1}:\dots:1]$ over $\mathbb Q$, so $h_F=\log\max(1,|p|)$, $h_\zeta=\log\max(|u|,|p|^e,1)$, and $h_S=h_\zeta-e h_F$ for the corresponding representatives up to bounded terms. This checks the two different rates. The use of the realization lemma, rather than merely these explicit coordinates, establishes the stronger control on arbitrary future blowups.

## 5. Naive stronger forms fail, and the decisive conditional warning

### 5.1 Unconditional: a generic sequence can concentrate on an exceptional divisor

Let $X=\mathbb P^2_\mathbb Q$, blow up $o=[0:0:1]$, with exceptional divisor $E$ and pullback line class $H$. The resolved pencil $[x:y:z]\mapsto[x:y]$ has class $H-E$; hence on the birational open
$$
h_E(P_Y)=h_H(P)-h_{\mathbb P^1}([x:y])+O(1).
$$
Take $P_j=[N_j a_j:N_j b_j:1]$, with bounded-growth positive integers $a_j,b_j$ and $N_j$ arbitrarily larger (e.g. choose both from growing grids and $\log N_j$ much bigger than the grid log-size). At each $j$ choose the grid size bigger than the degrees of the finitely many forbidden polynomials in the enumeration of proper closed subvarieties, and take $N_j$ fixed first. The substitution $(a,b)\mapsto (N_j a,N_j b)$ preserves nonzero polynomials, so a grid point avoids all $j$ forbidden sets by the elementary grid vanishing bound. The resulting sequence is generic. Its height $h_H=\log N_j+O(\log\max(a_j,b_j))$ whereas the pencil height is $O(\log\max(a_j,b_j))$. Thus
$$
h_E(P_{j,Y})/h_H(P_j)\longrightarrow1
$$
rather than zero. The geometric very-free direction on the base lifts with exceptional functional zero, because a general moving line avoids any fixed point. Genericity alone cannot imply the exceptional-null b-height identity. This is why the naive equality of all arithmetic b-directions with geometric very-free b-directions is false even on a plane.

An additional unconditional stronger failure: a smooth anisotropic conic over $\mathbb Q$, e.g. $x^2+y^2+z^2=0$, is geometrically rationally connected with nonempty very-free cone but has no rational points even over $\mathbb R$, let alone $\mathbb Q$. The finite-extension allowance cannot be dropped (over a splitting field the curve becomes $\mathbb P^1$). This is not the principal new barrier, but fixes the field quantifier.

### 5.2 Conditional: the tempting full ordinary movable cone on special varieties is too large

Assume only Vojta's empty-boundary height inequality for rational points over each fixed number field: for every $\varepsilon>0$, off a proper closed subset $h_{K_X}\le\varepsilon h_H+O(1)$. Every generic height direction then obeys $K_X\cdot\gamma\le0$.

Blow up $\mathbb P^2$ at the 16 rational transverse intersections of the two quartics $\prod_{i=1}^4(x-iz)=0$ and $\prod_{j=1}^4(y-jz)=0$. Let $H_0$ denote the pullback of a line, $E_i$ the exceptional curves, and $B=4H_0-\sum E_i$ the nef pencil (the transverse base locus is resolved). Then $A=H_0+B=5H_0-\sum E_i$ is ample: it meets every nonexceptional irreducible curve positively by $H_0$ and nefness of $B$, meets each exceptional curve positively by $B$, and $A^2=25-16=9>0$. Apply Nakai–Moishezon on the surface. Yet
$$
K_X\cdot A=(-3H_0+\sum E_i)\cdot(5H_0-\sum E_i)=-15+16=1.
$$
Its ample curve-class ray belongs to the movable cone, but cannot be an arithmetic direction over any fixed extension if Vojta's displayed inequality holds. This is a rational, hence geometrically RC and Campana-special, surface. Thus the earlier naive guess “all movable directions on special varieties” would fail under Vojta; EHCD deliberately replaces the full cone by the very-free cone (canonical nonpositive). The December 2026 Vojta manuscript is relevant to this warning, but **is not needed for any central definition, unconditional model, or potential-density implication above**.

## 6. What follows after a proof; what is still missing

If proved, EHCD would imply a full correct directional law for geometrically rationally connected varieties, stronger in explicit content than simple potential density. Three concrete lines of long-horizon work would share the same object:

1. **Birational height and proximity geometry.** Determine how the exceptional-null spectrum varies with the base model, compare competing model choices, construct arithmetic tests separating boundary faces, and eventually classify nonzero compatible exceptional b-directions rather than discarding them. The equality identifies a large canonical zero-concentration stratum of an arithmetic b-spectrum.
2. **Rational-curve geometry and arithmetic construction.** Classify the very-free curve cone, its extreme rays and degenerations, find uniform fields and arithmetic construction of height rays, including directions lying at its boundary. The exact models above reduce this to rational parameter spaces, but a general RC Hom scheme need not have dense points over one finite field. It is the core gap.
3. **Arithmetic dynamics and global/local distribution.** Study distribution of the realizing sequences at places, how direction constraints interact with adelic heights, specialization and smooth fibrations; determine whether and how to generalize the cone to special varieties without covering rational curves. These refinements are not consequences of EHCD until further theorems are proved.

The genuine forced output is equality of a model-compatible arithmetic spectrum with a geometric cone and the corresponding potential-density result. Existence of a canonical measure on that spectrum, local equidistribution, a field-degree bound, general Bombieri–Lang, and full Campana specialness duality are **not** asserted consequences.

## 7. Prior-art firewall and falsification

* Campana's potential-density conjecture and specialness/core theory are inherited; [Campana's original classification](https://numdam.org/articles/10.5802/aif.2027/) and [survey](https://arxiv.org/abs/1001.3763) define the context; [Bartsch–Javanpeykar–Rousseau, Weakly special threefolds and nondensity of rational points](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70348) (2025/2026 publication context) states the conjecture and clarifies weak versus actual specialness. This manuscript is not renaming that conjecture: the normalized all-divisor spectrum over one field with all exceptional tests and its very-free comparison cone are the proposed new precise objects.
* Peyre's multiheight theory and the recent [de Saxcé, Local distribution of rational points in flag varieties](https://www.math.univ-paris13.fr/~desaxce/publications/local_distribution.pdf), §4 and Theorem 2.1, study multiheight distributions inside dual effective cones. This is central prior art. We do not invent multiheights, and the unconditional split homogeneous cases are certainly related. The new restriction to exceptional-null sequences over every birational model and comparison specifically with the very-free cone in the geometrically RC setting were not found stated as this exact duality in the dated search.
* [Yasufuku, Vojta's conjecture for multiple blowups of the plane](https://www.cck.dendai.ac.jp/~yasufuku/vojtaP2.pdf) and [GCD inequalities inspired by Vojta's conjecture](https://link.springer.com/article/10.1007/s00605-024-02018-1) are relevant to the exceptional-proximity tests; blowup heights as gcd/proximity are established. Their results do not prove simultaneous exceptional-null realization along prescribed very-free slopes on arbitrary RC varieties.
* [Symmetric products and puncturing Campana-special varieties](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.70108), first published 17 December 2025, establishes particular potential-density results and counterexamples to puncturing conjectures. This is another reason not to equate naive absence of hyperbolicity with our arithmetic statement.
* December 2026: [OpenAI's Vojta/Bombieri–Lang proof manuscript](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026) and [Turchet's consequence note](https://amosturchet.github.io/0812-consequences/) distinguish the nondensity side from potential density of special varieties. We do not presume these recent claims verified in this project. Our reduction is independent of them; accepting the relevant empty-boundary inequality would make the obstruction in §5.2 unconditional.
* Rational-connectedness, smoothing of very free curves (see [Kollár's notes on rational curves](https://www.math.tecnico.ulisboa.pt/~acannas/Geometry/kollar.pdf) and [Debarre, Introduction to Mori Theory](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/M2.pdf)), height machine, Northcott, and numerical divisor theory are classical ingredients, used with their hypotheses. No claim of new proofs of those tools.

**Most dangerous falsifiers:** (i) an exceptional-null sequence on a geometrically RC variety whose slope lies outside the closed very-free cone (this would destroy equality in the opposite direction even if potential density were true); (ii) a free-curve ray on a RC variety for which in every finite extension, either rational points cannot approach that slope generically or one higher-codimension proximity test forces a nonzero normalized exceptional height; (iii) a family of slopes each requiring different fields with no common extension attaining all directions. One cannot dismiss (i) by convexifying the arithmetic set, or (iii) by letting field degrees grow. The models prove that the law is nontrivial and attainable in rich geometric situations, not that those obstructions cannot occur.

**Assessment:** one exploratory original precise candidate in the arithmetic/birational continent, S*/SSS*-track. It provides a genuinely stronger directional arithmetic–curve comparison and strict implication to the rationally connected branch of the potential-density program, but no Hodge, BSD or full Campana implication and no proof of general equality. Its proximity to multiheight/density programs and the missing general construction prevent an honest SSS+ admission. The most valuable immediate next attack is to test nonconcentrating b-height directions on nonsplit rational surfaces and geometrically RC varieties that are not known potentially dense, instead of increasing the number of finite examples.
