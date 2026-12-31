Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Phase 2 scope · 31 December 2026 UTC

This is a test of the [unchanged Phase 1 predicate](../round-xcviii/README.md);
see the [prior literature review](../round-xcviii/firewall.md) for the two classical endpoints.
[Chudnovsky, Seymour and Sullivan](https://arxiv.org/abs/math/0702147) ask about
deleting arcs to destroy directed cycles. Minimizing over linear orders gives that
ordinary cost: deleting the backward arcs suffices, and any topological order after
deletion charges only deleted arcs. It does not follow that the order can be chosen
with the prefix outdegree constraint, even at the **same minimum cost**.

The [Kurz preprint](https://hexagonmath.org/2612.11946v1) and
[tagged materials](https://github.com/jameskurz-personal/feedback-arcs-triangle-free-digraphs/tree/v1.0.0)
are direct comparators for the ordinary bound (16/25 generally, and the half bound
in the small-template substitution results discussed in XCVIII). This round requires
an actual order paying both tests at every prefix. Its four-cell theorem uses complete
cyclic interfaces and arbitrary good interiors, not arbitrary interface deletions.
The computed prime examples show that unrestricted and constrained costs can
differ even without a substitution decomposition. This is not a refutation of
any ordinary feedback-set bound.

A targeted search for prefix/peeling constraints with triangle-free feedback
orders, and rechecking the above primary sources, did not identify a resolution
of this coupled law. This limited screen is not a claim of originality or
logical independence, or certification of external proofs. Neither classical
conjecture is used as a premise. No new standalone benchmark.
