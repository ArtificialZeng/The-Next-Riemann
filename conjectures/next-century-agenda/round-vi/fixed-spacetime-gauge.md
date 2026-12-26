# Fixed-Spacetime Derived Gauge Universality (FSDGU)

**Origin:** Original candidate formulated here (the precise fixed-background, global derived statement; not a claim to have invented moduli universality). **Status:** open, speculative SSS* impact nomination, not SSS+ admission or a proved result. The quantifiers are the research target, not a consequence of the cited classical realization theorem.

## 1. A single fixed continuum, all projective derived geometry

Put $k=\overline{\mathbb Q}\subset\mathbb C$. For a smooth connected polarized projective surface $(S,H)/k$, let
$$
\mathcal B_{S,H}(r,L,c_2)
$$
be the derived moduli of slope-stable rank $r$ vector bundles with determinant identified with a specified line bundle $L$, second Chern number $c_2$, rigidified by the central finite scalar automorphisms $\mu_r$. Equivalently use the stable fixed-determinant derived moduli stack and remove this finite gerbe; no universal untwisted bundle is assumed on its coarse space. Stability is tested on geometric fibers. The tangent at $E$ is $R\Gamma(S,\operatorname{End}_0 E)[1]$. Its nonzero cohomology can occur in degrees zero and one. We fix a Kähler metric in the class of $H$ on the complex surface, not one metric for each target.

**Conjecture.** There exists one such $(S,H)$ with the following property. For every nonempty connected finite-presentation quasi-smooth derived $k$-scheme $Z$ whose classical truncation is projective, there are integers $r\ge2$, $m\ge0$, and $c_2\in\mathbb Z$, a line bundle $L$ on $S$, and an open-and-closed connected derived component $\mathcal C\subset\mathcal B_{S,H}(r,L,c_2)$ such that
$$
\boxed{\quad\mathcal C\simeq Z\times\mathbb P^m_k\quad}
$$
as derived $k$-schemes.

Here quasi-smooth means the cotangent complex is perfect of Tor amplitude $[-1,0]$. Projectivity concerns $t_0 Z$, not a choice of an embedding of a derived structure into ordinary projective space. The smooth projective factor is explicitly permitted; it cannot hide obstruction cohomology, nonreduced structure or derived higher homotopy sheaves. We require an entire component, rather than a locally closed locus inside an unrelated component, a formal germ, a retraction, or a bijection of closed points. The surface, polarization, and continuum differential operator do not change; rank, determinant and topological charge may change. No moving background, quiver, stable pairs, torsion-free boundary sheaves, or auxiliary matter fields are allowed.

The single mechanism is **universality of the zero set of one gauge equation across bundle sectors**. On $S(\mathbb C)$, Kobayashi–Hitchin identifies the classical stable bundle moduli with irreducible projectively anti-self-dual (ASD) unitary connections with specified determinant connection, modulo determinant-one gauge transformations and the remaining scalar rigidification. The trace-free equation is $F_{A,0}^{+}=0$. The Dolbeault deformation complex and the gauge deformation complex yield the corresponding tangent and obstruction spaces. The conjecture concerns the algebraic derived enhancement; it does not assume that an arbitrary analytic derived enhancement has already been identified with it. It is neither a quantum existence/uniqueness assertion nor a mass-gap theorem.

## 2. Three unconditional barriers

### 2.1 A rank-dependent elliptic obstruction theorem

Let $S$ now be any fixed compact Kähler surface with metric $g$. There is a finite constant $B_g$ depending only on this metric such that for every slope-stable bundle $E$ of rank $r$, irrespective of determinant or second Chern number,
$$
\dim_{\mathbb C}\operatorname{Ext}^2(E,E)_0\le B_g(r^2-1).
$$
In particular allowing unbounded charge at bounded rank cannot realize every quasi-smooth projective derived scheme even after multiplication by a smooth projective factor.

**Proof.** Use its Hermite–Einstein connection $A$ with harmonic determinant. The real trace-free ASD obstruction space is the kernel of $d_A^{+*}:\Omega^+(\mathfrak{su}(E))\to\Omega^1(\mathfrak{su}(E))$. The real deformation Weitzenböck formula on self-dual two-forms reads
$$
2d_A^+d_A^{+*}=\nabla_A^*\nabla_A+
\bigl(\operatorname{Scal}_g/3-2W^+_g\bigr)+\text{commutator with }F_A^+.
$$
Since $F_A^+$ is central, the commutator term vanishes. Choose $K\ge0$ with the metric curvature endomorphism bounded below by $-K$. On every vector of the obstruction kernel the Rayleigh quotient of the connection Laplacian is at most $K$. By the min–max principle the kernel dimension is at most the eigenvalue counting function at $K$. For any $t>0$, this is at most $e^{tK}\operatorname{Tr}(e^{-t\nabla_A^*\nabla_A})$. Heat-semigroup domination for a metric connection (the Kato inequality, followed by scalar heat kernel comparison on the diagonal) bounds this trace by $3(r^2-1)\operatorname{Tr}(e^{-t\Delta_g})$; the self-dual real two-form factor has rank three. All terms on the right are independent of bundle charge. By the Kähler identities, the harmonic trace-free Dolbeault $(0,2)$-forms and their adjoints give real self-dual harmonic obstructions: the $(0,2)$ form is recovered from its corresponding real form. Thus even the weaker inequality $\dim_{\mathbb C}\operatorname{Ext}^2_0\le\dim_{\mathbb R}H_A^2$ suffices. Take $B_g=3e^{tK}\operatorname{Tr}(e^{-t\Delta_g})$. QED.

For example define $Z_q$ to be the derived zero locus of the identically zero section of the rank-$q$ vector space over a point. Its coordinate cdga is the exterior algebra on $q$ generators of cohomological degree $-1$ with zero differential. Its truncation is a point, $H^0(T)=0$, $\dim H^1(T)=q$. The product with $\mathbb P^m$ still has $q$-dimensional obstruction at each point. So any realizing sequence on a fixed $S$ satisfies
$$
r\ge \sqrt{1+q/B_g}.
$$
This is a continuum elliptic lower bound, not a finite search heuristic. It also precludes replacing the increasing unitary groups by a single fixed-rank ASD operator in this statement.

### 2.2 Field-size obstruction

If $k=\mathbb C$ and the surface/polarization are fixed, no such law can cover *all* complex algebraic targets. The discrete numerical bundle data are countable, but a fixed determinant $L$ could vary in a positive-dimensional Picard variety. This does **not** by itself create uncountably many distinct moduli: each connected component of $\operatorname{Pic}(S)$ is a torsor under $\operatorname{Pic}^0(S)$, and every element of $\operatorname{Pic}^0(S)(\mathbb C)$ has an $r$-th root there. Tensoring by it carries fixed-determinant stable moduli into one another, preserving stability and Chern numbers. Hence there are at most countably many moduli types and connected components for fixed $(S,H)$: each discrete type is finite type and has finitely many connected components. There are uncountably many pairwise nonisomorphic elliptic curves $C$, and $C\times\mathbb P^m$ determines $C$ (its Albanese variety). This contradicts global universality over all complex targets. The countable arithmetic field in the statement is essential.

### 2.3 The background cannot be arbitrary

For a K3 surface, Serre duality identifies $\operatorname{Ext}^2(E,E)_0$ with the dual of the trace-free endomorphisms for every stable bundle, since $K_S\simeq\mathcal O_S$. It vanishes. K3 surfaces therefore cannot realize $Z_q$ for $q>0$, whatever their charge or rank. This distinguishes the conjecture from a naive assertion about every four-dimensional gauge background.

## 3. Unconditional global correspondence and exact calibration

The following test identifies an entire moduli problem on one fixed four-real-dimensional background with a genuinely global nonlinear-geometric space, not just a tangent germ.

**Proposition.** Fix a smooth projective curve $C/k$ of genus $g\ge2$, $S_0=C\times\mathbb P^1$, and a product polarization. For $\gcd(r,d)=1$, a line bundle $L_C$ of degree $d$, and $p:S_0\to C$, the derived stable fixed-determinant locally-free moduli of rank $r$, determinant $p^*L_C$ and $c_2=0$, rigidified as above, is the ordinary smooth projective curve moduli $M_C(r,L_C)$. This works simultaneously for all coprime $(r,d)$ on $S_0$.

**Proof.** A stable curve bundle has an irreducible Hermite–Einstein connection. Its pullback to the product is again irreducible Hermite–Einstein for the product metric (its mean curvature remains central and constant), so the pullback is slope-stable by Kobayashi–Hitchin; it has the specified determinant and $c_2=0$. Conversely a stable bundle on $S_0$ has a Hermite–Einstein connection. Here $c_1^2=c_2=0$, so its discriminant vanishes. The Chern–Weil equality for Hermite–Einstein bundles makes the trace-free curvature identically zero. The harmonic determinant curvature pulls back from $C$. On each $\mathbb P^1$ fiber the entire curvature is zero, so its restriction is holomorphically trivial by simple connectedness. Cohomology and base change then show that $p_*E$ is a vector bundle and the evaluation $p^*p_*E\to E$ an isomorphism. Any destabilizing subsheaf on the curve would pull back to a destabilizing subsheaf on the surface (degrees along the product polarization are multiplied by the same positive constant). Thus $p_*E$ is stable. The same fiberwise triviality and relative cohomology/base change apply to families over arbitrary ordinary bases, including nonreduced bases. These constructions descend over $k$: triviality and evaluation are checked after the faithfully flat extension to $\mathbb C$ on geometric fibers. Determinant identifications and finite scalar automorphisms are respected. Because the coprime curve moduli is projective and stable, this gives the whole classical fixed-data moduli. Finally Künneth gives
$$
R\Gamma(S_0,\operatorname{End}_0p^*V)\simeq
R\Gamma(C,\operatorname{End}_0V),
$$
as $H^{>0}(\mathbb P^1,\mathcal O)=0$. The degree-two groups vanish, so the derived stable moduli on $S_0$ is smooth and underived; the same is true on the curve. QED.

**Exact genus-two calibration.** Take $g=r=2$ and $d$ odd. Newstead's classical theorem identifies $M_C(2,L_C)$ with a smooth complete intersection $X=(2,2)\subset\mathbb P^5$. It is a threefold. For hyperplane class $h$,
$$
\int_Xh^3=4,\qquad c(T_X)=(1+h)^6(1+2h)^{-2}=1+2h+3h^2
\quad\bmod h^4.
$$
Consequently $c_1^3[X]=32, c_1c_2[X]=24, c_3[X]=0$. Weak Lefschetz and Poincaré duality give $b_0=b_2=b_4=b_6=1$, $b_1=b_5=0$, and $\chi=0$ gives $b_3=4$. The result is not claiming a new description of Newstead's moduli space. It supplies an exact gauge/geometry/topology anchor on a fixed spacetime with the full (here smooth) derived component. The obstructed universal surface remains to be constructed.

## 4. What follows if FSDGU is true

* **Gauge/derived geometry dictionary.** Every projective quasi-smooth derived scheme has an entire fixed-spacetime instanton sector realizing its derived structure, up to a specified smooth factor. Tangent complexes and higher homotopy sheaves are preserved, not just closed points or classical local equations.
* **Virtual intersection theory.** Products with a smooth $\mathbb P^m$ have virtual fundamental class $[Z]^{\rm vir}\times[\mathbb P^m]$. Pullbacks of classes from $Z$, intersected with the $m$-th power of the projective hyperplane class and pushed forward, recover virtual numerical invariants of $Z$. The same principle applies to the virtual structure sheaf with the projective factor and its known pushforward. This is an existential realization, not an efficient or canonical way to find the sector.
* **Arithmetic motives.** For any smooth connected projective $Y/k$, its pure Chow motive is a direct summand of the motive of the realized smooth gauge sector, by the projective bundle formula $h(Y\times\mathbb P^m)=\bigoplus_{j=0}^m h(Y)(j)$. Thus the idempotent- and Tate-completed category generated by motives of smooth projective sectors on this one background, with arbitrary algebraic correspondences as morphisms, contains all pure Chow motives. This does not prove that natural gauge correspondences alone generate the morphisms, and it neither proves the Hodge conjecture nor identifies period values with quantum partition functions.
* **Topology.** Every smooth projective arithmetic variety is recovered as a direct factor in this global moduli sense; its rational cohomology is a direct summand via projection and a point of the projective factor. The statement does not realize arbitrary manifolds, nor settle Floer or chromatic classifications.

The sharp independent axis is making a **fixed nonlinear continuum equation** universally expressive for derived projective geometry, with the number of internal degrees of freedom measured by rank and charge rather than changing the ambient spacetime. It bridges nonlinear elliptic PDE/gauge theory, derived algebraic geometry/virtual intersections, and arithmetic motives/topology. None of these bridges relies on solving Yang–Mills mass gap or Navier–Stokes first.

## 5. Post-proof century test

If the theorem were formalized tomorrow, it would supply a set of previously unavailable realizations rather than a finished classification. For a target $Z$, define its rank spectrum
$$
R_S(Z)=\{r\ge2:\text{a component in the assertion exists for some }L,c_2,m\}
$$
and the corresponding set of feasible triples $(r,|c_2|,m)$. These are well-defined derived-isomorphism invariants relative to the fixed surface. The conjecture would make the minimum rank finite for *every* target, while the elliptic obstruction gives an unbounded lower bound. It therefore forces a genuine new comparison problem between gauge resources and derived geometry. In particular:

* Years 1–20: effective construction of sectors, sharp rank/charge bounds versus obstruction size, Hodge data, heights and presentation complexity; identify minimal universal backgrounds.
* Years 20–50: construct functorial sector assignments and gauge correspondences; determine when derived cobordism, virtual integration, and motivic operations can be carried out intrinsically in the sector language.
* Years 50–100: seek spectral or analytic formulas for those invariants; classify universality under changing the gauge group, metric, and dimension; investigate independently justified quantization and wall crossing, rather than asserting it follows from classical ASD.

The category with all algebraic correspondences and the rank spectrum are mathematically defined now; universality would force their applicability to every target. The promised new machinery is a research program, not a logically guaranteed timetable or automatic invention of a new cohomology theory.

## 6. Prior-art boundary and kill paths

* Vakil, [Murphy's Law in algebraic geometry](https://arxiv.org/abs/math/0411469): local singularity types up to smooth equivalence, not all global projective derived components of one surface.
* Kapovich–Millson, [Universality of representation varieties of 3-manifold groups](https://msp.org/gt/2017/21-4/gt-v21-n4-p01-s.pdf): representation germs with a varying source manifold, not the fixed four-dimensional equation here.
* [Complete Evaluation Kernels and Prescribed Moduli of Stable Bundles on Surfaces](https://hexagonmath.org/pdf/2612.01901v1) (December 2026 preprint), Theorems 1.1, 1.4, 1.5, 19.1 and §20.2: particularly important contemporary antecedent. It claims exact classical projective scheme realization with a surface depending on the input, finite lists on a common surface, and uniform length families associated with a fixed source. Its §20.2 expressly distinguishes the classical comparison from a derived equivalence and does not assert one fixed surface for all projective schemes. We do not appropriate that result or assume its generalization. The present quantifiers and derived global equality are precisely the missing step; independent checking of this recent preprint and priority remains necessary.
* Thomas Parker, [Gauge theories on four dimensional Riemannian manifolds](https://users.math.msu.edu/users/parker/gaugetheories_parker.pdf), curvature decomposition and Weitzenböck formulas; Masaki Tsukamoto, [ASD deformation and Weitzenböck estimates](https://www.math.kyoto-u.ac.jp/preprint/2013/01Tsukamoto.pdf). We use standard connection heat-semigroup domination from Kato's inequality, not a new heat-kernel theorem.
* [Intersection of two quadrics: modular interpretation and Hitchin morphism](https://math.univ-cotedazur.fr/u/hoering/articles/a53-two-quadrics-modular.pdf), introduction and Newstead 1968 Theorem 1, for the curve calibration.

**Most dangerous falsifier:** Find a global invariant of every compact component of fixed-surface stable locally free bundles (e.g. a restriction on the virtual tangent K-class, determinant of cohomology, Hodge structure or behavior at bubbling) incompatible with a projective quasi-smooth target even after every possible projective factor. A strong route is to analyze derived points $Z_q$ with nonzero obstruction but zero tangent, then permit a projective factor and test whether fixed-surface gauge obstruction bundles can be trivial of arbitrary rank. Another is to show that any fixed surface has a general structural obstruction to compactness of an entire stable locally free component beyond particular charge ranges. Existing realization with a varying surface will not answer either question. The target is false if every fixed surface has even one forbidden projective derived target. The statement is intentionally vulnerable to that attack.

**Grade:** SSS* impact nomination, strictly conditional. The scale comes from the breadth of the genuinely fixed-background derived dictionary if true, not from difficulty or from the existence of the 2026 classical realization theorem. No proof of the central conjecture, external SSS recognition or verified SSS+ status is claimed.
