# All triples agree. Do four worlds disagree?

18 December 2026. Specified after the eight-world experiment and before collecting any data for this comparison. The eight-world data have not been used to compute any fourfold overlaps.

For each trial generate $N$ equilibrium hard spheres as in 08. Set $L=\sqrt N/2$ and make four blocks of $L$ initial velocities with two independent Maxwell alternatives in each slot. Other velocities and all positions are shared. Prepare two sets of four worlds using the same input. Each world is specified by four bits.

| Design | World 1 | World 2 | World 3 | World 4 |
|---|---|---|---|---|
| A | 1000 | 0100 | 0010 | 0001 |
| B | 0000 | 1100 | 1010 | 0110 |

Every two worlds in a design differ at exactly $2L$ velocities. Every three see one block that is constant and exactly one block of each of the three possible nontrivial binary splits, up to exchanging the two alternatives. Thus every one-, two- and three-world law is **identical between the designs**, at every $N$ and at every time, in ideal equilibrium after accounting for the permutation of input labels. This concerns label-invariant observations or an independently randomized relabeling of all inputs. In the full set of four, A has four separating blocks and B has three.

Prediction. Let $U_j(t)$ denote the mean over sets of $j$ worlds of the fraction of particle labels whose complete histories coincide throughout that set. Take $t_s=(\log(N/(2L))+s)/14.7338911$. I predict a positive mean difference $U_4^B-U_4^A$ in the transition region. At very early centered times the anticipated leading term is $e^s/(2c)$, with $c\approx1.03585$, from the additional initial block. At later times saturation matters. In the proposed kinetic model lower orders match and the fourth-order difference evolves by a positive linear equation. The much stronger claim that the fourth-order gap has a strictly positive large-system limit at every fixed $s$ remains to be tested.

Primary endpoint $s=0.5$ at N = 16384. Secondary points $s=-1.5,-0.5,1.5$. Negative controls are the corresponding mean differences in $U_2,U_3$, predicted to vanish in expectation. Report paired differences within a trial and descriptive standard errors across trials. Use 96, 64, 36 and 24 trials at N = 256, 1024, 4096 and 16384 respectively, seeds 339001–339004. Store every pair, triple and quadruple fraction at each time. Simulate until $t _ {1.5}$ plus 0.001. Run the deterministic solver with 53-bit significands as in the earlier experiment. Check all the target fractions against the consistency of equivalence relations. Failure to find a gap would challenge the new principle and leave 08 by itself intact. A gap already present initially has size $L/N$ and goes to zero. The issue is whether the dynamics amplifies that difference to order one.

The model-independent part is exact indistinguishability on every strict subset of worlds after permutation of input labels. The predicted sign in the mechanical scaling is a conjecture. There is no general assumption that every deterministic system must give that sign.
