# A non-sharp upper bound for any bounded history

**Status** · Derivation from a published nuclearity estimate, pending independent review. Combined with the [pulse construction](02-pulses.md), it identifies the growth exponent under uniform dilation for the [stated model](02-light.md). The geometry-dependent coefficient remains conjectural.

Take any open double cone $O_r$ containing the whole control history, with a spatial base of radius $r$ at its widest time. Work first in $\hbar=c=1$. Let $\Omega$ be the vacuum, $H$ the positive vacuum-subtracted free Hamiltonian and $\mathcal A(O_r)$ the Maxwell field algebra. Free causal propagation places every allowed smeared field in that double-cone algebra. The strict containment of the compact smearing supports also permits approximation of time-slice smearings by spacetime smearings inside the cone. The algebra is closed under the finite products and bounded strong limits used here.

### 1. A local phase-space estimate

We use [Buchholz and Jacobi, DESY 87-012, definition on PDF p. 3 and Theorem 4.1 on PDF p. 11](https://lib-extopc.kek.jp/preprints/PDF/1987/8704/8704378.pdf#page=11) ([journal version](https://doi.org/10.1007/BF00401160)). For $0<\beta\le r$, the set of vectors $e^{-\beta H}U\Omega$ for local unitaries has nuclearity index at most

$$
\nu\le \exp[C(r/\beta)^3].
$$

Specifically, for every $\epsilon>0$ there are unit vectors $u_n$ and bounded linear functionals $\ell_n$ on the field Hilbert space such that each vector $v$ in this set expands as $\sum_n\ell_n(v)u_n$, with $\sum_n\sup_v|\ell_n(v)|\le\nu+\epsilon$. The source uses local isometries, which include unitaries.

The same expansion extends to $v=e^{-\beta H}A\Omega$ for any local contraction $A$, with the sum of suprema bounded by $2(\nu+\epsilon)$. Indeed the real and imaginary parts of $A$ are self-adjoint contractions, and each such $B$ is the average of the two unitaries $B\pm i\sqrt{1-B^2}$.

### 2. Keep the estimate independent of register size

Purify the finite register by adjoining an idle finite reference. The final joint pure vector has a finite Schmidt decomposition $\sum_j\sqrt{p_j}\psi_j\otimes e_j$ over positive weights. In a register basis extending these $e_j$, the corresponding column of the joint unitary has entries $A_j$ in $\mathcal A(O_r)$, with

$$
A_j\Omega=\sqrt{p_j}\psi_j,\qquad \sum_j A_j^{\ast}A_j\le I.
$$

The inequality allows zero Schmidt terms to be dropped. The map $a\mapsto\sum_j a_j A_j$ from Euclidean coefficient space to the algebra is a contraction, by Cauchy–Schwarz applied to each input vector.

Define $T a=e^{-\beta H}\sum_j a_j A_j\Omega$. Composing with the expansion above gives a sum of rank-one maps whose trace norms total at most $2(\nu+\epsilon)$. Let $\epsilon$ decrease to zero. Then $\Vert T\Vert _ 1\le 2\nu$, uniformly over register dimension and number of control steps. Bounding the columns one at a time would lose this uniformity.

### 3. Convert to entropy

Pair $T$ with the isometry sending coordinate vectors to the $\psi_j$. Write $E_j=\langle H\rangle _ {\psi_j}$ in the quadratic-form sense, so that $\sum_j p_jE_j\le E$. Jensen’s inequality, first for the spectral measure of $H$ and then for the weights $p_j$, gives

$$
2\nu\ge\Vert T\Vert _ 1\ge
\sum_j\sqrt{p_j}\langle\psi_j,e^{-\beta H}\psi_j\rangle
\ge\sum_j p_j e^{-\frac12\log p_j-\beta E_j}
\ge e^{S/2-\beta E}.
$$

Here $S=-\sum_j p_j\ln p_j$ is the entropy of the complete outgoing field in nats. Consequently,

$$
N(W,E)\le 2\ln 2+2C(r/\beta)^3+2\beta E.
$$

When $Er\ge 1$, choose $\beta=r(Er)^{-1/4}$. Restoring units,

$$
N(W,E)\le 2\ln 2+2(C+1)\left(\frac{Er}{\hbar c}\right)^{3/4}.
$$

This estimate uses only the final energy constraint. It therefore still applies under the stricter peak constraint.

### 4. What this decides

A fixed nonempty allowed history contains a ball for a positive time and fits inside a finite double cone. Both radii grow linearly under common dilation. The lower construction and upper argument together give $N(LW,E)=\Theta _ {W,E}(L^{3/4})$ at fixed $E>0$, conditional on the stated field model and the cited result.

A containing cone can cover a vast amount of space and time in which the controller never acts. For a long thin history of duration $T$, the cube of its enclosing radius can grow as $(cT)^3$ while the proposed ray volume grows as $R^2cT$. That is why the upper bound cannot identify the sharp entropy or the benefit of moving a machine or delaying a pulse.

[Return to the conjecture](02-light.md)
