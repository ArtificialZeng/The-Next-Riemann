Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

# Round XCVII · Literature boundary · 31 December 2026 UTC

Search snapshot, not certification of priority or peer review. None of these results is a premise of the Lean proof.

## Directed girth and feedback

* [Sullivan, 2006, §§2–3 and references 29–31](https://arxiv.org/pdf/math/0605646) records Caccetta–Häggkvist (1978). Distinguish Shen's 1998 directed-triangle estimate from his 2002 general-girth work. [Hladký–Král'–Norin](https://arxiv.org/abs/0908.2791) (Combinatorica 2017) give the flag-algebra triangle threshold 0.3465. [Xiang, Hexagon 2612.00396v2](https://hexagonmath.org/2612.00396v2) reports rational order-six certificates for 0.3385 using CKLS and 0.3387 using the older feedback bound. These are reported thresholds, not a proof at 1/3; we did not audit the certificates.
* [Grzesik–Jaworska–Kuc, November](https://arxiv.org/abs/2611.22909) treat the Kelly–Kühn–Osthus exact-length question for sufficiently large lengths and orders, not length three. [Liang–Xu, 2013](https://doi.org/10.12386/A2013sxxb0049) force a cycle of length **at most four** at 0.28724. [Li, Hexagon 2612.09243](https://hexagonmath.org/2612.09243v1) proposes an additive one over the ceiling, also not enough at n/3.
* CSS (2008) seeks half the missing pairs, not the established factor one. [Chen–Karson–Liu–Shen](https://arxiv.org/abs/0909.2468) report 0.8616 after Dunkum–Hamburger–Pór's 0.88 (2011 publication). [Chen–Hou–Liu, September 2026](https://arxiv.org/abs/2609.06462) use only missing **cross** pairs in 4-free bipartite digraphs. [Peng–Wu](https://hexagonmath.org/2612.01193v1) refute Reed's binary partition route: a single cut charged only against crossing holes is not our stepwise order condition.
* The strongest general feedback estimate located here is a **preprint claim**: [Kurz, 30 December 2026](https://hexagonmath.org/2612.11946v1), 16/25 by computer certificate and 2/3 separately in Lean. Neither is 1/2. The suggested Benenson 173/246 attribution could not be independently sourced by name, fraction or topic; we do not rely on it. The numerical 16/25 is smaller. No assertion of an exhaustive best-bound search.

## Vertex and ordering tests

[Bourneuf–Charbit–Coulomb–Thomassé, 24 November](https://arxiv.org/abs/2611.32872) give an alternative proof of Seymour's second-neighborhood conjecture using the OpenAI reduction. Vertices at **shortest directed distance two** are neither outneighbors nor inneighbors in a 3-free graph (a backward edge would close a triangle). Thus the second-neighborhood conclusion supplies Thomassé's missing-degree inequality, not simultaneous in-degree control. Merely ending a two-step walk is not enough.

Compare [Sullivan §6](https://arxiv.org/pdf/math/0605646): 6.6 (Compromise, second out-neighbors versus in-neighbors), 6.12 (Thomassé), 6.20 (Hoàng–Reed's cycle packing), 6.28 (DeVos, a common vertex distribution comparing neighborhood masses), 6.29 (Lichiardopol, a path in a minimal feedback set). None states simultaneous stepwise balance with a cumulative half-budget.

Searched arXiv-indexed and web literature by both proposed names and by triangle-free oriented graph, outdegree/indegree/nonneighbors, order, cut and feedback terminology. Direct Hexagon catalogue searches included TriBalancedVertex, PrefixTriBalancedCSS, 3-free, directed triangle, feedback arc, Sullivan and Caccetta. No earlier exact proof or refutation identified in the sources inspected. Naming and indexing are incomplete. The single-vertex question is not decided by this round. The proposed ordering law is false regardless of priority; neither classical endpoint is refuted or claimed proved.
