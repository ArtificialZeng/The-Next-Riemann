# Coset counts on a line · derivations, failure modes and experiments

[Statement](11-coset-counts.md) · [中文](11-coset-counts.zh.md) · [Script](verify_14.py) · [Transcript](verify_14.txt)

**Status on 18 December 2026.** One conjecture. Sections 1–3 and the obstructions in §5 are unconditional. Section 4 is conditional. The examples in §6 concern finite fields of the specified sizes. No external review or priority claim is implied.

## 1. Why the subgroup can be arbitrary

Write $n=p-1$, $G=(\mathbb F_p^\times)^s$, $U=\mathbb F_p\setminus\lbrace a_i:1\le i\le s\rbrace$, $N=p-s$, $v(x)=(x-a_i) _ i$. For $H\le G$ of index $m$, the loads of $v(U)$ in $G/H$ are $N_c$, of mean $\mu=N/m$. For each fixed $\epsilon>0$ the proposed upper bound is $p^\epsilon\sqrt{1+\mu}$ on every absolute deviation, for all sufficiently large primes and all $s\le p^\delta$ with some $\delta=\delta(\epsilon)>0$.

In logarithm coordinates, $G$ is a product of cyclic groups of order $n$. Every subgroup is the common kernel of its annihilating characters, by finite abelian duality. Thus a coset is precisely a feasible system of linear congruences on the logarithms. Changing log bases does not change the set of possible partitions. Multiplying any of the coordinate functions by a nonzero constant just translates all the labels. In particular any pair of distinct shifts reduces by an affine change and a coordinate scaling to $(x,1-x)$ with $x\ne0,1$.

This formulation grew out of a failure of the single-character approach. Estimating one Fourier mode at a time does not control their alignment at one quotient value to the proposed scale. The index can exceed $p$, and the number of coordinates and the modular coefficients can all grow.

## 2. Unconditional bounds and a limit of using only absolute values

Let $\mathcal X$ be the $m$ characters of $G$ trivial on $H$, and $S _ \rho=\sum _ {x\in U}\rho(v(x))$. Orthogonality gives

$$
mN_c-N=\sum _ {\rho\in\mathcal X\setminus\lbrace 1\rbrace }\overline{\rho(c)}S _ \rho,\qquad
\frac1m\sum_c\vert N_c-\mu\vert^2=\frac1{m^2}\sum _ {\rho\ne1,\ \rho\in\mathcal X}\vert S _ \rho\vert^2.
$$

For each nontrivial $\rho$, write the coordinate characters as powers of a common generator. At least one finite zero has nonzero exponent modulo $n$ since the shifts are distinct. The resulting rank-one Kummer sheaf on the line minus the shifts and infinity is geometrically nontrivial and tame. The curve bound gives $\vert S _ \rho\vert\le(s-1)\sqrt p$. Indeed compact cohomology in degrees zero and two vanishes, the tame Euler characteristic yields middle dimension $s-1$, and [Deligne's weight theorem, 3.3.1](https://www.numdam.org/item/PMIHES_1980__52__137_0/) bounds the trace. See also [Michel, §4](https://swc-math.github.io/aws/2016/2016MichelNotes.pdf#page=10). This handles characters trivial at some coordinates, because we still delete all the shifts.

Consequently the proposed scale holds in root mean square with factor $s-1$, and individually with factor at most $(s-1)\sqrt{mp/(p-s)}$. It follows in full strength for $s,m=p^{o(1)}$. More generally the fraction of cells with discrepancy above $p^\epsilon\sqrt{1+\mu}$ is at most $(s-1)^2p^{1-2\epsilon}/(m+N)$. This allows a small fraction of catastrophic cells precisely when the question is interesting.

**Why the individual Weil bounds alone leave room for failure.** Take an abstract quotient of size $m$ near $\sqrt p$ and distribute $N=p-2$ balls. Place $\lfloor\sqrt p/4\rfloor$ of them in one distinguished bin first, then distribute all the rest as evenly as possible, using at most one extra per bin. For instance take $m=\lfloor\sqrt p/2\rfloor$. Each nonconstant Fourier coefficient has modulus below $\sqrt p$ by the triangle inequality, while the distinguished excess is $\asymp\sqrt p$ against a predicted scale $\asymp p^{1/4}$. This is an obstruction to reasoning from those inequalities alone. It need not be the histogram of any line or even an admissible quotient of a particular prime.

## 3. An exact two-dimensional benchmark

Use the coordinates $(x,1-x)$. For $H\le(\mathbb F_p^\times)^2$ put $h=\vert H\vert$, and let $r_1,r_2,r_3$ be its intersection sizes with the horizontal axis $v=1$, the vertical axis $u=1$ and the diagonal $u=v$. Then

$$
\boxed{\displaystyle\sum _ {c}N_c^2=p+h-r_1-r_2-r_3.}
$$

The left side counts ordered pairs $x,y$ with $(x/y,(1-x)/(1-y))=(u,v)\in H$. The identity contributes $p-2$. Away from the three exceptional lines there is exactly one solution, $y=(1-v)/(u-v)$ and $x=uy$. Both are different from zero and one. The three lines meet pairwise only at the identity, so their union in $H$ has size $r_1+r_2+r_3-2$. This proves the formula. Equivalently the log image has no repeated nonzero ordered difference.

Two consequences are useful checks. Every single cell satisfies $N_c(N_c-1)\le h-r_1-r_2-r_3+2$. For the product of two index $d$ subgroups, $m=d^2$ and each $r_i=n/d$. Hence

$$
\frac1m\sum_c(N_c-\mu)^2
=\frac{p-3(p-1)/d+(2p-3)/d^2}{d^2}.
$$

Already $d=3$ for primes $p\equiv1\bmod3$ gives $(2p+6)/81$, forcing a cell with deviation of order at least $\sqrt\mu$. For $d$ growing with $d^2=o(p)$ the variance is asymptotic to $\mu$. A smaller fixed exponent on $1+\mu$ is untenable. At the sparse end $H=\lbrace 1\rbrace$ gives cells of mass one and mean tending to zero. Dropping the additive one would also fail.

## 4. Distinct consequences of the proposed bound

All constants in this section may depend on a fixed positive gap $\gamma$. Each deduction uses the single statement on the [main page](11-coset-counts.md).

### 4.1. Sparse polynomials with exponents as large as the field

Let $A,B,C\ne0$, $0<u<v$ and $g=\gcd(u,v,n)$. The image $H$ of $t\mapsto(t^u,t^v)$ has size $n/g$, and every image point has $g$ preimages. The roots of $At^u+Bt^v+C=0$ correspond to intersections of $(x,1-x)$ with $(-A/C,-B/C)H$, via $x=-At^u/C$. Here $m=ng$ and $\mu<1$. Thus the number of roots is at most $g p^{o(1)}$. This includes exponent collisions modulo $n$, even the constant-zero function case where $g=n$.

The unconditioned pair bound in §3 recovers the square-root order of [Kelley and Owen, Theorem 1.2](https://arxiv.org/pdf/1510.01758#page=2). [Kelley, §3](https://arxiv.org/pdf/1602.00208#page=5) investigates much finer logarithmic bounds in the absence of coset obstructions. Our proposed trinomial implication does not yield the logarithmic bound or that paper's general sparse-polynomial conclusion.

### 4.2. Additive basis threshold and a point count

For multiplicative cosets $A,B$ of sizes $h,k$, the representations $a+b=t\ne0$ correspond to $x=a/t$ and $1-x=b/t$. The subgroup is a product, $m=n^2/(hk)$ and $\mu=(p-2)hk/n^2$. Thus every nonzero target has $(1+o(1))hk/p$ representations when $hk\ge p^{1+\gamma}$. When $hk\le p$ every such count is $p^{o(1)}$. Zero is excluded because $B=-A$ gives a deterministic exception.

For $d\mid n$, the nonzero affine solutions of $aX^d+bY^d=t$ with $abt\ne0$ therefore number

$$
p-2+O\left(p^{o(1)}(d\sqrt p+d^2)\right).
$$

Indeed each pair has $d^2$ preimages. Thus an asymptotic would persist for $d\le p^{1/2-\gamma}$, including growing-genus curves. Compare the degree dependence of the classical point counts reviewed by [Mattarei, pp. 1–2](https://arxiv.org/pdf/math/0511339#page=1). This is the geometric form of the additive deduction, counted here only once.

### 4.3. Adaptive parity queries, sign patterns and learning

Choose $x$ uniformly in $U$. Encode $\eta(x-a_i)$ as a bit, using zero for the sign $+1$. This is reduction of each logarithm modulo two. Any consistent leaf of a deterministic adaptive parity-query tree specifies a linear system, even when the next query depends on the previous answers. Rank $r$ on that path gives a coset of index $2^r$. Under a uniform word the same leaf has probability $2^{-r}$. If $r\le(1-\gamma)\log_2 p$, the relative error is at most $p^{-\gamma/2+o(1)}$ uniformly over leaves. Inconsistent paths have probability zero under both laws. Summing against uniform leaf probabilities gives the same upper order for total variation, without paying for the number of leaves. Conditioning on independent coins covers randomized trees with the same pathwise bound.

Individual bit tests imply shattering of **every** set of at most $(1-\gamma)\log_2 p$ shifts by translates of the squares. Thus the prime-field VC dimension is $(1+o(1))\log_2 p$ by the upper bound of $p$ translates. Compare [McDonald, Sahay and Wyman, Conjecture 1.3 and Theorem 1.4](https://arxiv.org/pdf/2210.03789#page=4). Their question ranges over prime powers. This argument is restricted to primes. A more recent [manuscript by Li](https://hexagonmath.org/pdf/2611.01475v1#page=1) distinguishes finding a large shattered subset from shattering every specified set. No assertion about the best current constant is needed here.

An additional test uses **large** rank. For $p\equiv1\bmod4$, a clique of more than $\lceil\log_2 p\rceil$ vertices in the Paley graph gives the all-positive pattern on any chosen $\lceil\log_2 p\rceil$ of its vertices for every remaining vertex. Since the corresponding mean is below one, this would force clique size $p^{o(1)}$. The conclusion also follows from a different conjecture in entry 10, so it is not counted as another independent reason to upgrade the tier.

## 5. What fails, and what would actually refute 11?

**Square fields.** Over $\mathbb F _ {r^2}$ with $r$ an odd prime, let $H=(\mathbb F_r^\times)^2$ and use $(x,1-x)$. Then $m=(r+1)^2$, $\mu<1$, yet the identity coset contains $r-2$ points. The formal extension to prime powers fails even with two shifts.

**Repeated shifts.** If both shifts are zero, the diagonal subgroup contains all $p-1$ images with index $p-1$. Distinctness removes this deterministic relation. In fact for distinct shifts every nonconstant character product has nontrivial inertia somewhere as shown in §2.

**No absolute constant in place of the subpower.** Let $s=\lceil\log_2 p\rceil$ and use the all-squares coset. An absolute constant would imply clique size at most $\lceil\log_2 p\rceil+O(1)$ on primes $p\equiv1\bmod4$. This conflicts with the superlogarithmic lower bound along a sequence of primes attributed to Graham and Ringrose in [Magsino, Mixon and Parshall, §1](https://par.nsf.gov/servlets/purl/10178460#page=1). The subpower formulation deliberately allows slowly growing excess.

**Refutation target.** It suffices to produce an infinite sequence with $s=p^{o(1)}$ and a fixed $\epsilon>0$ on which some cell has absolute excess or deficit at least $p^\epsilon\sqrt{1+\mu}$. In particular a polynomially growing trinomial root count after division by the common exponent factor, a sequence of omitted nonzero sums with $hk\ge p^{1+\gamma}$, or an omitted sign pattern at any fixed fraction below the bit threshold would suffice. None is established here.

## 6. Reproducible search and retained outlier

Run `python3 -B verify_14.py` under Python 3.13.5 with the standard library. Compare stdout to [the record](verify_14.txt). The program uses only exact arithmetic, no random input. The statistic printed as maxQ is the largest squared standardized discrepancy

$$
Q=\frac{(mN_c-N)^2}{m(m+N)}.
$$

**All two-coordinate quotients.** For 17 primes from 5 through 2521 the program uses the least positive primitive root and the logarithm pair $(u,v)$ of $(x,1-x)$. Every subgroup lifts uniquely to a lattice in $\mathbb Z^2$ containing $n\mathbb Z^2$. Its basis is $(a,0),(b,d)$, where $a,d\mid n$, $0\le b<a$ and $a\mid bn/d$. Indeed the second coordinates generate $d\mathbb Z$, the horizontal vectors generate $a\mathbb Z$, and the lift of $d$ reduces uniquely modulo $a$. The reduced label is

$$
((u-b\lfloor v/d\rfloor)\bmod a,\ v\bmod d).
$$

This checks 104,072 subgroups. Their quotients contain 897,813,274 cells in total. Empty cells are counted implicitly from the index, never by storing hundreds of millions of zeros. Every histogram is checked against §3. For $p\le19$ the script also constructs the subgroups explicitly and recomputes occupied cell counts by membership.

**Prespecified higher-dimensional tests.** For $p=67,257,1009,4093,65537$ take the first six nonnegative integers or the first six powers of the least positive primitive root. All 2,825 binary row spaces on six coordinates are tested for each set of shifts via reduced echelon forms. The program also tests 1,522 order $n$ quotient maps in dimension four with weights $(1,t,t^2+1,t^3-1)$ and shifts $0,1,2,3$ at four primes. These do not exhaust general high-dimensional subgroups.

**Post-selection and a separate range.** The largest plane value in the first scan was $1244748961/14091300$ at $p=2521$, with $a=90,b=60,d=30$. The identity cell has 14 points against mean $2519/2700$. This prompted a separate scan of identity cells given by

$$
x,\ 1-x\in(\mathbb F_p^\times)^d,\qquad x(1-x)\in(\mathbb F_p^\times)^{3d},
\qquad 6d\mid p-1.
$$

The index is $3d^2$. In logs write $u=dU,v=dV$ and require $U+V\equiv0\bmod3$. The solution set is closed under $x\mapsto 1-x$ and $x\mapsto1/x$. For inversion the new pair of logs is $(-u,v-u+n/2)$, which preserves these constraints. Orbits have size at most six. Multiple hits should therefore not be interpreted as independent observations.

Using direct modular powers, the program first recovers all 14 points and then checks every eligible $(p,d)$ with $2521<p\le50000$ and $p/2\le3d^2\le2p$. Among 1,763 such pairs the largest $Q$ was $969580916929/8063514576$ at $(37441,156)$ with 14 points. The held-out range is disjoint from the original **plane** scan. Only this special family was checked there. A finite maximum estimates neither an asymptotic exponent nor a probability of truth.

**Literature boundary.** The search covered sparse roots, Fermat curve point bounds, shifted subgroups, Paley graphs and shattering by square translates. The cited results explain the individual comparisons. They do not establish that the general formulation has no prior equivalent. This is an AI-assisted proposal for independent review.
