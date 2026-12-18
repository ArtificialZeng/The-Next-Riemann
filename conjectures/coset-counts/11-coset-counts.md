# 11 · How evenly does a line meet multiplicative cosets?

[中文导读](11-coset-counts.zh.md) · [Derivations and attempted refutations](DELIV-14.md) · [Exact tests](verify_14.txt) · [Code](verify_14.py)

**One point on a line. Many ways to compress its coordinates. Can a single output be much more crowded than the average predicts?**

Pick a prime $p$. Subtract two different constants from each field element, discard zeros and record the two discrete logarithms. A line has become a set of points on a modular grid. Divide this grid into parallel classes by any system of linear congruences. Can one class collect a power of $p$ more points than its natural fluctuation scale allows?

The same question makes sense with many coordinates. It has a formulation that needs neither a primitive root nor a choice of coordinates on the quotient.

## The coset counting conjecture

Let $p$ tend to infinity through odd primes. Take any positive integer $s=p^{o(1)}$, distinct $a_1,\ldots,a_s$ in $\mathbb F_p$, and **any subgroup** $H$ of $G=(\mathbb F_p^\times)^s$. Write $m=[G:H]$. In the domain $U=\mathbb F_p\setminus\lbrace a_1,\ldots,a_s\rbrace$ put

$$
v(x)=(x-a_1,\ldots,x-a_s),\qquad
N_c=\lvert\lbrace x\in U:v(x)\in c\rbrace\rvert ,\qquad
\mu=\frac{p-s}{m}
$$

for every coset $c\in G/H$. The conjecture is the single uniform bound

$$
\boxed{\displaystyle \max _ {c\in G/H}\vert N_c-\mu\vert\ \le\ p^{o(1)}\sqrt{1+\mu}.}
$$

Precisely, for every $\epsilon>0$ there should exist $\delta>0$ and $p_0$ such that for every prime $p\ge p_0$ the right side can be taken as $p^\epsilon\sqrt{1+\mu}$ for all $1\le s\le p^\delta$ and all choices above. The quotient order is unrestricted. The additive one allows integer counts when the average is tiny.

**Why this particular scale?** For a uniformly chosen coset, the root mean square deviation is at most $s\sqrt{p/m}$ by ordinary character sums. Already two coordinates can nearly attain this scale. The conjecture asks whether the worst coset can beat the typical scale by a fixed power. The classical estimate for an individual coset loses a factor of roughly $\sqrt m$ in the dense range. The [derivations](DELIV-14.md) give exact identities in both regimes.

## Three consequences from the same formula

1. **Sparse polynomials.** A trinomial over $\mathbb F_p$ with nonzero coefficients and exponents $0<u<v$ would have at most $\gcd(u,v,p-1)\thinspace p^{o(1)}$ nonzero roots. Even when the exponents grow like $p$, the reduced number of roots would be subpolynomial.
2. **Additive representations.** Any two multiplicative cosets of sizes $h,k$ with $hk\ge p^{1+\gamma}$ for fixed $\gamma>0$ would sum to every nonzero field element with $(1+o(1))hk/p$ representations. Below the threshold, $hk\le p$ would give at most $p^{o(1)}$ representations of any nonzero target.
3. **Learning and linear observations.** Form a binary word from the quadratic characters of all $s$ coordinates. Every adaptive decision tree making at most $(1-\gamma)\log_2 p$ independent parity queries along each path would have every leaf probability within relative $p^{-\gamma/2+o(1)}$ of a uniform random word. In particular **every** set of that many shifts realizes every prescribed sign pattern, even avoiding all zero positions.

The first consequence uses a cyclic subgroup of **small size**. The second uses a product subgroup. The third uses arbitrary binary quotients of growing dimension. A test in one family need not see a failure in another.

## Where to try to break it

The fastest tests are two-dimensional. Scan $x^u(1-x)^v$ for unexpectedly large fibers, or find two cosets with a missing sum well above the product threshold. At the other extreme, search for a system of parity equations that selects too many shifts. A single finite outlier can guide this search. A refutation of the asymptotic statement needs a family with a fixed positive exponent.

The restriction to prime fields is necessary. In a square field the subfield supplies nearly a full square root of the field size in a coset with mean below one. The [proof and finite audit](DELIV-14.md) distinguish this counterexample from the open prime-field case.

**Status.** Proposed here for scrutiny. No historical tier, priority, external review or time-to-solution claim is made. The conjecture asks about concentration across all characters of a quotient. The local matrix conjecture 10 concerns one character at a time on arbitrary submatrices with a fixed formula. Neither implication is assumed.
