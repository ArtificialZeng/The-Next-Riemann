# Exponential topology can coexist with linear arithmetic complexity

**Original supporting countermodels, 27 December 2026.** No new complexity flagship. These obstructions apply to using intrinsic unweighted topology or positive support as a universal circuit lower-bound certificate. They do not rule out every functorial, cancellation-sensitive geometric invariant.

## Theorem A: smooth complex affine quartics, exponentially many real components

Fix rational \(0<\epsilon<1\). The polynomial
\[
 f_n(x)=\sum_{i=1}^n(x_i^2-1)^2-\epsilon
\]
has degree four, and a straight-line arithmetic circuit of size at most \(4n+1\) (square, subtract, square, add). Its complex affine zero locus is smooth: vanishing gradient forces \(x_i\in\{0,\pm1\}\) for each coordinate, then the sum is integral, contradicting \(\epsilon\). The real locus consists of exactly \(2^n\) connected components for \(n\ge2\), each diffeomorphic to \(S^{n-1}\). Indeed all \(x_i\ne0\) by \((x_i^2-1)^2\le\epsilon<1\); in each orthant the map \(y_i=x_i^2-1\) diffeomorphically identifies the locus with the sphere \(\sum y_i^2=\epsilon\) (all \(y_i>-1\)). The \(n=1\) locus instead consists of four points, one \(S^0\) per orthant, so the same sphere statement holds with the component count adjusted. Thus exponential Betti count is not evidence of large unrestricted circuit size, even with smoothness, bounded degree and a genuinely nontrivial topology.

## Theorem B: projective primitive middle rank is also blind to circuits

The smooth Fermat quartic \(X_n=\{\sum_{i=0}^n x_i^4=0\}\subset\mathbb P^n\), \(n\ge2\), likewise has a linear-size degree-four circuit. Its middle primitive Betti number is
\[
 b_{\rm prim}(X_n)=\frac{3^{n+1}+3(-1)^{n-1}}4.
\]
Indeed smoothness follows from the partial derivatives over \(\mathbb C\). For a degree-\(d\) smooth projective hypersurface, the tangent total Chern class is \((1+h)^{n+1}/(1+dh)\), and \(\int_X h^{n-1}=d\). Gauss--Bonnet gives
\[
 \chi(X)=d\sum_{i=0}^{n-1}\binom{n+1}{n-1-i}(-d)^i
        =n+1+\frac{(1-d)^{n+1}-1}{d}.
\]
Weak Lefschetz and Poincaré duality identify all cohomology outside the middle degree with the ambient cohomology; in the middle degree its ambient summand consists of one class if \(n-1\) is even and none otherwise. Hence \(\chi(X)=n+(-1)^{n-1}b_{\rm prim}\); setting \(d=4\) yields the formula. Even primitive rank (not merely number of components) is exponentially large despite linear circuit size. This does not give a bound on the full Hodge structure or on its algebraic use in a circuit-sensitive model.

## Literature firewall and why no lower-bound conjecture is nominated

The positive-support route already encounters the primary [ECCC 2020/191](https://eccc.weizmann.ac.il/report/2020/191/) result on spanning-tree polynomials of constant-degree expanders: unrestricted circuits of polynomial size follow by the matrix-tree theorem, while monotone arithmetic circuits can require exponential size. Hrubeš's [epsilon-sensitive monotone lower bounds](https://arxiv.org/abs/2109.06941) framework already studies quantitative sensitivity to negative coefficients. Dropping the cancellation partner or replacing unrestricted circuits by a positive relaxation would return to the NFCR failure, not fix it.

The [24 November 2026 OpenAI preprint *Paths, trees and grids separate Valiant's hierarchy*](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026) reports VP≠VNP over every field and classifications of graph state-sum families. Its [formalization notes](https://github.com/openai/math/blob/main/lean/docs/379.md) distinguish formalized qualitative separations from the unformalized stated quantitative square-grid lower bound. We have not independently audited those proofs. A target solely implying the claimed separation must be reassessed against this public result; it is not treated as an untouched open frontier. [Recent proof-system-strength research](https://arxiv.org/abs/2610.33938) further makes rank-based proof barriers an existing program. Quantum candidates still have to pass Round XIV's isospectral comparison and Round XV's constant-depth CNOT realization. A noncommuting invariant of full local operator algebras would need an actual complexity reduction, not merely detect a code or a nontrivial Berry phase.

These tests exclude naive topological, motivic-rank and monotone-cost shortcuts. No replacement passing the unrestricted-cancellation gate and an independent major open consequence emerged in this round.
