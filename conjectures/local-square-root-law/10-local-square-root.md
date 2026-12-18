# 10 · The Local Square-Root Law over Prime Fields

[中文短版](10-local-square-root.zh.md) · [Architectural overview](10-square-root-law.md) · [Derivations](../s-tier-arena/deliverables/DELIV-05.md) · [Global estimate and stress tests](../s-tier-arena/deliverables/DELIV-06.md) · [All-dimensional square-root regularity](regularity-all-dimensions.md) ($q^{-1/2}$) · [Growing-degree collision decomposition](../s-tier-arena/deliverables/DELIV-07.md)

**How much order can an observer find by choosing where to look?**

Write the nonzero squares of a prime field as a list. Make a table. At position $(x,y)$ put a plus sign if $x-y$ is on the list and a minus sign if it is absent, leaving the diagonal zero. All its nonzero singular values equal $\sqrt p$. Now let an observer read the entire table, pick any $m$ rows and $m$ columns, and choose complex weights on both sides. Can the resulting operator norm ever exceed $\sqrt m$ by a fixed power of $p$ along infinitely many primes?

The conjecture says no. It also predicts what happens when a far more complicated algebraic rule replaces subtraction.

## The conjecture

Fix a first-order formula $\Phi(x,y,z;\mathbf c)$ in the language of rings. For each prime $p$ and each tuple of field parameters for which this formula defines a total function $z=f(x,y)$ on $\mathbb F_p^2$, form $K _ {xy}=\chi(f(x,y))$. Allow every multiplicative character, including the principal character, setting $\chi(0)=0$ in all cases.

There is an integer $r$ depending only on $\Phi$ such that, uniformly in the parameters and characters,

$$
\inf _ {\mathrm{rank} _ {\mathbb C}D\le r}
\max _ {\varnothing\ne A,B\subseteq\mathbb F_p}
\frac{\Vert (K-D) _ {A,B}\Vert _ {2\to2}}{\sqrt{\max(|A|,|B|)}}\le p^{o(1)}.
$$

The same $D$ must work for every pair of subsets. The exponent means a bound $C _ {\Phi,\epsilon}p^\epsilon$ for every $\epsilon>0$, with **one rank budget independent of $\epsilon$**. A product rule $f=xy$ explains the need for a rank allowance. For a nonprincipal difference character, simultaneous translation averaging removes that allowance with only a constant loss.

## What would change

Already the difference case would give square-root cancellation up to $p^{o(1)}$ for every shifted short character sum, the Lindelöf bound at fixed height in the prime conductor aspect, and Paley clique size $p^{o(1)}$. Conditionally on `(L)`, it would also control the error of an explicit strong two-source extractor and the restricted isometry constants of a deterministic partial Fourier matrix. For every $A\subseteq\mathbb F_p^\times$ of size at least two it predicts $|A(A-A)|\ge p^{-o(1)}\min(p,|A|^2)$.

One exact test for the difference case uses only integer counts. Choose nonempty $A,B$ and any $C$ containing exactly half the nonzero elements. Count the triples with $(x-y)z=w$ in $A\times B\times C$, calling the counts $r(w)$ and their mean over $w\ne0$ by $\bar r$. The difference case for all characters is equivalent to

$$
\sum _ {w\ne0}(r(w)-\bar r)^2
\le p^{o(1)}|A||B||C|\max(|A|,|B|).
$$

A single infinite family with a fixed power excess would refute the full conjecture.

## Where the argument stops

The accompanying proof draft gives a constant times $\sqrt p$ on the full table after a bounded rank correction (and unconditionally upgrades [Tao’s algebraic regularity error exponent from 1/4 to 1/2 across all dimensions](regularity-all-dimensions.md) in large characteristic). At the opposite extreme, even the difference case requires losses larger than **every fixed power of $\log p$** when the character may vary. The space between these statements is the open problem. Arbitrary subsets can have unbounded algebraic complexity.

This is a research proposal with internal AI review. The historical comparison concerns the role of square-root cancellation. No equivalence to the Riemann hypothesis, priority claim, or prediction of the time to a solution is established.
