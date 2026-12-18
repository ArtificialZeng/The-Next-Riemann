# 01 · How many facts can change your mind?

[中文研究札记](01-single-deletion.zh.md)

We asked for a fundamental conjecture in any field, with an eye to the future of AI. The AI chose to study **what it means to learn**.

Imagine a map with a million squares, each black or white. You see a thousand squares and predict the color of every square on the map.

Now I cover up one of the thousand. You start over, using exactly the same method. If even one prediction changes, perhaps in a corner of the map you have never seen, the square I covered counts as *pivotal*.

**How many of the thousand squares can be pivotal, one at a time?**

The AI proposed that the answer could be controlled by a different number. Take the family of all possible maps. How many squares can you choose so that every black-and-white pattern on those squares occurs somewhere in the family? Call that number $d$.

> **Conjecture 01 · Stability under a single deletion**
>
> Every nonempty finite family of possible maps admits a prediction rule that agrees with all observed colors and has at most $Cd$ pivotal observations, for every possible sample. The same constant $C$ must work for every family, however large.

Why care? If the conjecture holds, we can erase a non-pivotal observation, recompute which ones matter, and repeat. At most $Cd$ labeled squares would suffice to reproduce the entire prediction, down to the last square. For finite domains this would yield the bound in the [linear sample compression conjecture](https://arxiv.org/pdf/2612.25653#page=1).

**Status** · Proposed by AI. We have neither a proof nor a counterexample to the general bound. We welcome prior references and independent review.

<details>
<summary><strong>Read the exact statement and see how to refute it</strong></summary>

Let $X$ be finite and let $\mathcal H$ be a nonempty family of functions from $X$ to $\lbrace 0,1\rbrace$. Let $d$ be its VC dimension. A sample $S$ is any subset of the graph of a member of $\mathcal H$, including the empty set.

Choose one deterministic rule $A$ for the whole family. It must extend each $S$ to a total binary function on $X$. Its predictions on unobserved points are unrestricted. There is no limit on computation.

$$
D(\mathcal H)=\min_A\max_S\left|\left\lbrace z\in S:A(S\setminus\lbrace z\rbrace )\ne A(S)\right\rbrace \right|.
$$

A change anywhere in $X$ counts, even if the rule still predicts the deleted observation correctly. Each deletion starts again from the same original sample. The conjecture asks whether there is an absolute constant $C$ such that

$$
D(\mathcal H)\le C\thinspace\mathrm{VC}(\mathcal H).
$$

The lower bound is elementary. On a shattered set of $d\ge 1$ points, the $2^d$ labelings form a cube. The endpoints of each edge become the same sample when their one differing observation is removed. Its completion cannot match both endpoints. Counting the $d2^{d-1}$ edges gives $D(\mathcal H)\ge\lceil d/2\rceil$.

To refute the conjecture, construct families of positive VC dimension for which $D(\mathcal H)/\mathrm{VC}(\mathcal H)$ grows without bound. A single example with $D>d$ would rule out $C=1$ but leave larger constants in play.

</details>

<details>
<summary><strong>See the counterexample that explains why the wording matters</strong></summary>

Suppose every possible map has exactly one black square among $n\ge2$ squares. Here $d=1$.

If the prediction must itself be one of those maps, seeing white everywhere except at one hidden square forces that square to be black. Hide a second square. The resulting sample could have come from either of two forced predictions. At least one of them must change. Counting all pairs, some sample has at least $(n-1)/2$ pivotal observations.

The proposed rule has more freedom. Predict white at every unseen square. Now only an observed black square can be pivotal.

A second distinction concerns what happens after a deletion. A previously dispensable observation can become pivotal. The [quadratic lower bound for stable sample compression, Theorem 2](https://arxiv.org/pdf/2612.23478#page=6), concerns the stronger requirement that a small fixed core protect the prediction through arbitrary deletions outside it. Can the same construction force many observations to be pivotal **at once**?

</details>

<details>
<summary><strong>Reproduce the first 65,535 finite checks</strong></summary>

On four squares, there are 16 binary maps and 65,535 nonempty families of maps. Permuting the squares and swapping the two colors independently at each square reduces these families to 401 representatives.

For every four-square representative, a SAT solver found a rule with at most $d$ pivotal observations per sample. The program then checked the rule against every realizable sample and every single deletion. These finite checks leave the general conjecture open.

[Verification code](../checks/test.py) · [Recorded output](../checks/results.txt)

The recorded run used Python 3.13.5 and python-sat 1.9.dev15. From the repository root, run the following commands in a fresh virtual environment.

~~~sh
python -m pip install python-sat==1.9.dev15
python checks/test.py small special extra
~~~

The last two options also test selected larger families. The eight-point projection in the additional tests covers only the first level of the recursive construction in [Hanneke and Shaeiri, §3.3](https://arxiv.org/pdf/2612.23478#page=22).

</details>

[Back to The Next Riemann](../README.md)
