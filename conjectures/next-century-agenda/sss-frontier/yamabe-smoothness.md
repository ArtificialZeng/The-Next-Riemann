# Yamabe–Smoothness Universality on the Topological Four-Sphere

**Proposed 26 December 2026 UTC. Speculative S* / SSS-track geometry–logic candidate, not proved and not ranked as a certified SSS problem.** The novelty target is computational universality with all underlying topological spaces fixed, together with a nonzero geometric gap.

[Round II overview](README.md) · [Adversarial screening](audit.md)

## 1. One canonical yes/no gap

For a closed smooth four-manifold M let

$$
Y(M)=\sup_{[g]}\inf_{u>0}
\frac{\int_M(6|\nabla_g u|^2+R_g u^2)\,dv_g}
{(\int_M u^4\,dv_g)^{1/2}}
$$

be its smooth Yamabe invariant. Use finite abstract combinatorial PL triangulations as inputs; in dimension four the compatible smoothing is well-defined up to diffeomorphism. The conformal variational problem is the classical solved Yamabe problem. The proposed unsolved statement concerns a **uniform computation encoded in the smooth structure**.

> **Conjecture (YSU).** There exists a fixed positive rational c (the value 1 is a concrete stronger benchmark) and a total computable map from Turing machines M on blank input to finite combinatorial triangulations K_M of closed PL four-manifolds, such that **all** |K_M| are homeomorphic to the topological four-sphere S⁴, and
>
> $$
> M\text{ halts}\Rightarrow K_M\text{ is PL-homeomorphic to the standard sphere},\qquad
> M\text{ never halts}\Rightarrow Y(K_M)\le-c.
> $$
>
> The construction must always terminate, and the topological four-sphere promise must be proved on both branches, independently of halting. Computing for an undisclosed number of steps before choosing one of two known triangulations is not a total computable reduction.

By the classical Yamabe theorem a positive Yamabe invariant is equivalent to existence of a positive scalar curvature metric. Standard S⁴ has Y=8√6 π>0; in the negative case Y≤−c the smoothing cannot be standard. Thus this is an encoding of the halting problem wholly into the smooth/PL structure of one topological space, with an analytic margin. It is much stronger than merely producing exotic smoothings, or nonrecognition of a fixed manifold among arbitrary topologies.

## 2. Recent results that change the starting point

- [OpenAI, Exact Yamabe invariant of an exotic four-sphere, 4 December 2026](https://github.com/openai/math/blob/main/preprints/The-exact-Yamabe-invariant-of-an-exotic-four-sphere-December-4-2026/paper.pdf) claims a homotopy sphere with Y=−8√2 π. Its companion [Polynomial monopole degrees and infinitely many exotic four-spheres](https://github.com/openai/math/tree/main/preprints/Polynomial-monopole-degrees-and-infinitely-many-exotic-four-spheres-December-4-2026) claims infinitely many inequivalent negative-Y smoothings. [Andrew Sutherland's independent verification page](https://math.mit.edu/~drew/exotic4sphere/) reports machine checks of two independent proof developments of exotic sphere **existence**, including statement comparisons. The full scope of further invariants must be read separately. These are motivations, not evidence that YSU is true.
- [MacManus–Vankov, Undecidability in two-relator presentations and four-manifolds, 14 December 2026](https://arxiv.org/abs/2612.23192) reports that every closed connected triangulated four-manifold including S⁴ is topologically unrecognisable via balanced group-triviality reductions. It allows the homeomorphism type to change with input. It is not a reduction in which every output is known to be topologically a sphere.
- [Burke, PL Recognition After Two S²×S² Stabilisations is PSPACE-Hard](https://arxiv.org/abs/2609.15890) gives a related effective reduction in the stabilized setting, not the fixed-homeomorphism-type halting reduction.
- [Nabutovsky–Weinberger](https://arxiv.org/abs/math/9711225) studies computational complexity of variational Riemannian functionals using same-homology comparison manifolds in dimensions above four. The present proposal fixes the *full homeomorphism type* and requests a uniform scale-invariant curvature gap.

The decisive innovation, if achievable, is not merely exchanging a word problem for topological recognition or writing a new PDE on a known exotic example. It is encoding arbitrary computation after erasing all topological invariants.

## 3. Rigorously conditional consequences

### A. Fixed-topology PL recognition

Suppose YSU true. Deciding whether a combinatorial triangulation promised homeomorphic to S⁴ is PL standard would decide halting by applying the total reduction. Membership in the PL-standard class is semidecidable by enumerating Pachner sequences from the input to a fixed standard triangulation; the theorem on bistellar moves identifies PL homeomorphism with the existence of such a sequence. See [Pachner graph and recognition methods in dimension four](https://link.springer.com/article/10.1007/s00454-026-00818-w). The promise problem would thus be halting-complete in the usual positive-semidecision sense.

No complete computable smooth/PL invariant with decidable comparison to the standard four-sphere can exist on that promised input class. This is an algorithmic limitation of classifying smooth structures on a single fixed underlying manifold, not an obstruction from fundamental groups, homology, or Euler characteristic.

### B. Curvature optimization with constant accuracy

Every branch lies in the same topology. The existence of positive scalar curvature would be undecidable on that promised class because standard S⁴ admits it whereas Y≤−c does not. So would approximation of Y to a single absolute error c/3; classify by sign relative to, for example, −c/2. These statements are stronger than undecidability of exact equality of a numerical invariant.

To see a direct analytic equivalent, let R_g^- = max(0,−R_g). For every g and u,

$$
\int R_g u^2\,dv_g\ge-\|R_g^-\|_{L^2(g)}\left(\int u^4\,dv_g\right)^{1/2}.
$$

Including the nonnegative Dirichlet term, Y(M,[g])≥−||R_g^-||_2. Since Y(M)≥Y(M,[g]),

$$
\inf_g\|R_g^-\|_{L^2(g)}\ge\max(0,-Y(M)).
$$

For the reverse inequality use a sequence of conformal classes with Yamabe constants tending upward to Y(M), taking in each class a constant-scalar-curvature Yamabe minimizer. If its scalar curvature is negative, its L² negative-part norm equals the absolute value of the conformal Yamabe constant; if nonnegative the norm is zero. This proves the well-known exact variational relation

$$
\inf_g\|R_g^-\|_{L^2(g)}=\max(0,-Y(M)).
$$

The norm is scale-invariant in four dimensions. On standard S⁴ the infimum is zero, and in the nonhalting branch it is at least c. Thus the conjecture would give halting-hard fixed-error approximation of this concrete Riemannian variational minimum with no metric or topology outside the promised smooth class. The analytic identity and Yamabe theorem are classical; the missing result is the computational universality on S⁴.

### C. Nonrecursive combinatorial geometry

If a recursive function B(s) bounded the number of Pachner moves from every PL-standard four-sphere triangulation of size s to a fixed standard one, a brute-force search through the finite tree of length B(s) would recognize standard smooth structure on all promised inputs. Hence YSU implies **no such recursive bound**. Similarly, a recursive bound on a finite description of any complete verifiable normalization certificate would allow exhaustive bounded search, provided the certificate checker is decidable and sound on the promise. This does not follow merely from a family requiring billions of moves; it is a formal nonrecursive conclusion.

The same reduction rules out any r.e. uniform family of sound certificates covering all no-positive-scalar-curvature examples in this promised two-branch subclass. In the nonhalting branch such a certificate search would semidecide the complement of the halting set, which is not r.e. The assertion is about completeness of an effective family, not the impossibility of proving individual negative-Y examples.

### D. What not to infer

No algorithmic hardness of approximating curvature of an individual explicitly supplied metric is claimed; the hard operation is optimizing over all smooth metrics. It is not necessary that every exotic sphere has Y≤−c (the conjecture only constructs a promised subfamily). Nor does YSU imply that the general PL/smooth recognition problem is already resolved from the new exotic examples. Infinite free submonoids in the connected-sum monoid do not themselves imply undecidable equality. A computably enumerated list of distinguished smoothings can, in principle, have decidable recognition when a complete computable invariant exists.

## 4. The real gap to be attacked

Every usual group-theoretic recognition reduction that changes the fundamental group fails the fixed-topology promise. A successful mechanism must convert a machine or a balanced presentation to a smooth-topologically-trivial handle gadget **without deciding its word problem**, keeping the topological sphere in both outcomes, and encode the switch within smooth rather than topological cancellation. It must also prove a uniform curvature gap on negative instances, not only nondiffeomorphism. If an obvious enumerable invariant uniformly certified all nonhalting gadgets, that would contradict halting undecidability as above; this is a proof-design obstruction, not an argument against every possible analytic invariant.

Possible initial tasks: study exact changes to the December 2026 monopole and connected-sum constructions under a computable family of Kirby moves; attempt to encode a machine computation purely in smooth handle cancellation within a known homeomorphism type; or prove an obstruction theorem showing fixed-topology smooth recognition has a decidable finite-dimensional invariant. No such encoding has been produced in this work. It would be especially important to check whether subsequent independent reviews modify the exotic-sphere/Yamabe proofs.

**Screening:** the single fixed-topology, fixed-curvature-gap statement has potentially exceptional reach across four-dimensional topology, recursion, and geometric PDE. At present it is the most speculative of the three SSS-track candidates, not an SSS admission or proof.
