# Round LXXVIII — Campaign XXVII Phase 1: the two-defect rainbow normal form

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Verdict: GO-TO-PHASE-2 (provisional, no SSS+ seat).** The one selected TwoDefectNormalForm law is an unproved characteristic-independent bounded-color-defect assertion. The sharp constant-two filtration survived the finite screens. There are two exact kernel-checked conditional projections: frozen one-copy Rota, and quadratic White fiber connectivity for representable matroids in multiset degree at least their rank. Larson (July 2026) refutes ordinary single-element symmetric White; the candidate allows *arbitrary two-basis repartitions*. Unrestricted debt factors exactly into Rota plus square quadratic connectivity, but no such collapse is known at constant two. GO means an adversarial Phase-2 falsification target, not a proof, logical-independence result, priority claim or admitted seat.

## 1. Exact carrier and single structural law

Let K be any field, V a K-vector space, and b_i (i∈Fin n) actual Mathlib bases indexed by Fin n. Keep all n² occurrences (i,j) distinct even when their vector values coincide. PackState n n is an actual permutation from destination slots (c,j) to source occurrences. packValid requires Mathlib LinearIndependent for each full block (of dimension n); packRainbow means that the first coordinates in each block are bijective. rotaBasis_iff_rainbowPacking proves exact equivalence with the frozen row-permutation statement in both directions.

    D(P) = Σ_c (n − |{P(c,j).1 : j∈Fin n}|).

This counts missing color incidences, equivalently duplicate multiplicities, not rank deficiency or number of bad blocks. Exactly D=0 is rainbow; D=1 is impossible by label conservation (packRainbow_of_other_blocks, packDefect_ne_one). The identity partition is valid and has D=n(n−1) for n>0. A quadratic move redistributes the same total occurrences of at most two blocks into valid bases. Outside those blocks the slots are unchanged. packBlock_move_union, alignRows, packBlock_equal_path establish the exact set-level interpretation; slot reordering is a legal one-block move. No artificial vectors or signed states.

**One law:** for every input there exists one valid rainbow normal form Z such that every valid packing P can reach Z by a finite sequence of quadratic moves with D(P_t) ≤ D(P)+2 at every state. This is RainbowNormalForm with slack function constantly two. The common root is independent of P. It requires a nonempty rainbow basin (identity is always valid), not a vacuous assertion only about pairs of known rainbow packings. The allowance is absolute, independent of rank and field. No polynomial runtime or diameter is asserted.

normalForm_pair_path gives a path between any valid endpoints *through* the rainbow root with defect ≤max(D(P),D(Q))+2, and normalForm_rainbow_connected gives level-two connectivity of all rainbow packings. This genuinely couples the uncolored quadratic operation to a color resource across the entire path.

## 2. Counterexample-first physical calibrations

**Greedy failure over every field.** greedyBasis constructs the actual basis rows (e1,e2,e3), (e3,e2,e1), (e2+e3,e2,e1). The initial transversal (e1,e3,e2+e3) is independent, but any full arrangement retaining that first transversal fails: the remaining columns cannot both be independent. The different permutations (0,1,2), (0,2,1), (1,0,2) give three independent columns. Actual ZMod 2, ZMod 3 and Q instances are kernel-checked; the construction is field-uniform. Individual independent selections and ordinary basis partitioning do not solve simultaneous rainbow packing.

**Characteristic-sensitive actual matrices.** The 3×7 binary-column array is e1,e2,e3,e1+e2,e1+e3,e2+e3,e1+e2+e3. Its 35 increasing triples have six universal zero determinants; the seventh Fano line (zero-based 3,4,5) has determinant −2; the other 28 have determinant ±1. fanoMinor_det_cast transfers this profile to every field and fanoMinor_li_iff translates nonzero determinant to actual Mathlib independence. Every distinct pair is independent. The seventh triple is dependent over F2 and independent over F3 and Q. fanoRepresentation_iff proves existence of ANY 3×7 representation with exactly the seven Fano dependent triples iff 2=0: normalize an invertible basis triple, extract line incidences, cancel nonzero coordinates. nonFano_explicit_profile gives the six-line profile when 2≠0. The seventh triple has permanent 2, and det_permanent_defect3 is minus twice the three odd-permutation monomials; det_eq_permanent3_of_two_zero exposes sign loss. These are classical calibration theorems, not new representability or universal Alon–Tarsi results.

**Sharp Latin obstruction.** Take three identical standard basis rows. Label each occurrence 3c+d for color c and direction d. Every valid block contains all directions once. The actual permutation path:

    {0,4,8}  {1,5,6}  {2,3,7}
    {6,4,8}  {1,5,0}  {2,3,7}
    {6,4,2}  {1,5,0}  {8,3,7}
    {6,4,2}  {7,5,0}  {8,3,1}

has defects 0,2,2,0. Each step swaps equal-direction labels between two blocks. No zero-defect path can connect its endpoints even with arbitrary two-block repartitions: an unchanged third block fixes a cyclic shift and every other rainbow permutation graph must avoid that shift. A permutation of three points avoiding a cyclic shift is itself a cyclic shift. The terminal state is not cyclic. cyclicPacking_preserved_zero_path and latin_no_one_defect_path certify global nonreachability, not just lack of a greedy move. latin_two_defect_path is an explicit positive path. normalForm_requires_two_at_three proves any universal allowance must be at least two at rank three. The zero/one law was rejected before selection of the candidate.

**Positive normal forms, not just lucky endpoints.** rankTwo_normalForm holds for arbitrary two basis rows over any field. latin_rankThree_normalForm proves the *entire* rank-three identical-standard-basis family over every field. Normalize each block's slots by direction, preserving the actual blocks and their defect; the directions specify three color permutations, hence 6³=216 normalized codes. latinCode_certificate kernel-checks every explicit parent edge and cost/order bound: order strictly decreases, parent cost never increases, and current defect ≤cost≤current defect+2. The root is code 22; latinCode_path uses strong induction, not trust in the table-generating search. latinCode_normal_surj and packBlock_equal_defect_path lift the certificate to all actual valid labeled partitions. This is a nontrivial universal positive special case.

## 3. Kernel projections and anti-collapse boundary

- twoDefect_implies_rota: take the actual common root and convert it to row permutations. No copies or asymptotic relaxation.
- twoDefect_implies_squareQuadratic: forget defect and concatenate/reverse the paths to the common root. This is weak/quadratic White, not symmetric exchange. rank_padding_connectivity and squareQuadratic_implies_rectangular extend this projection to every k≥r for k bases in rank r. Add k−r independent directions to each input basis using an actual product module V×K^(k−r). Every valid padded block has exactly r original slots (paddedOriginalSlot_card), the originals are independent, and the extra directions are distinct. Project every padded move, using only legal slot alignments; endpoint lift/project block sets are exact. For k<r adding dummy bases could change connectivity; no such projection is claimed.
- occurrence_matching proves a permutation of occurrences exists from equality of every actual ground-label fiber cardinality; parallel labels are not identified. labelQuadStep_of_packStep and labelQuadPath_of_packPath give the literal quadratic multiset fiber paths. twoDefect_implies_label_multiset therefore gives quadratic White connectivity for represented ground-label tuples of equal multiplicity, in degree k≥r. This is the quadratic toric-fiber operation, not a proof of arbitrary algebraic Gröbner bases or all-degree White.

**Exact anti-collapse theorem:** normalForm_unrestricted_iff:

    RainbowNormalForm (fun n => n*n)
      ↔ RotaBasisConjecture ∧ SquareQuadraticConnectivity.

All defects ≤n². The selected two-unit filtration is the sharper question; merely imposing the unbounded root law would indeed be a conjunction. The Latin obstruction demonstrates that temporal color constraints are not vacuous even with existence and uncolored connectivity. It does NOT prove +2 is logically stronger than Rota plus quadratic connectivity: that is a Phase-2 attack. The two projections concern distinct open regimes in the scoped literature, not a proof of logical independence.

## 4. Exact finite search distinct from the kernel certificate

Normalize first basis to standard by GL3, each nonzero vector to first-nonzero coordinate 1, reorder remaining bases and swap their colors. These operations preserve validity, occurrence identity up to relabeling, quadratic moves and color defect. From 28 binary and 234 ternary unordered projective bases there are 406 and 27,495 unordered remaining pairs with repetition. Enumerate all 280 unordered partitions of nine labels into triples; check exact determinants mod p, use adjacency sharing one entire block, choose first rainbow root, then bottleneck Dijkstra minimizes maximal defect. Test EVERY valid partition to that same root. The unordered output quotient does not hide a path obstruction: lift each edge by retaining the label of the unchanged block, and adjust final block order by full two-block swaps (defect unchanged); slot alignment also preserves defect.

| Field | Normalized inputs | Total valid partitions | Largest D≤2 root component | Maximum bottleneck minus start defect |
|---|---:|---:|---:|---:|
| F2 | 406 | 21,132 | 52 | 2 |
| F3 | 27,495 | 2,510,841 | 120 | 2 |

All pass; the independent root replay is recorded in verification.txt. This is finite computational evidence, not a Lean proof of all rank-three vector matroids. The full identical-basis kernel theorem above uses its own 216-state certificate.

Exploratory rank-four sampled inputs: first basis identity; sample three ordered 4×4 bases by exact determinant rejection, uint32 LCG seed 0x6a09e667, update 1664525*s+1013904223 mod 2³², entry (s>>16) mod p. All six binary instances passed exact access for 497,088 valid partitions (31,104;110,976;118,272;113,472;81,792;41,472), maximum excess 2. Continuing seed for three ternary instances passed for 1,218,888 (567,528;178,128;473,232), maximum excess 0. These are sampled matrices, not exhaustive rank-four or kernel results.

## 5. Phase-2 conditions

A counterexample must have a valid starting partition and either no common rainbow root or an actual certified bottleneck exceeding its start defect+2 for every rainbow root. Search structured rank≥5 examples (Larson-type binary blocks, regular/near-regular matroids, sparse and dense characteristic-sensitive configurations); compute exact component certificates, not failure of one algorithm. Attack whether Rota plus quadratic White implies +2; investigate the missing k<r scope without fictitious buffers. A +2 countermodel or genuine collapse ends the track. This provisional GO is NOT SSS+ admission.

See [firewall](firewall.md), [six-gate audit](six-gate-audit.md), [verified replay](verification.txt).

### Reproducible rank-three computational screen

Save the indented standard-library Python below as a script and run it.

    #!/usr/bin/env python3
    """Exhaustive rank-three colored-basis D<=2 quadratic exchange calibration."""
    from itertools import combinations, combinations_with_replacement, product
    from heapq import heappush,heappop

    def partitions(items):
        if not items:
            yield ()
            return
        a, *tail = items
        for b in combinations(tail, 2):
            block = (a, *b)
            for rest in partitions(tuple(x for x in tail if x not in b)):
                yield (block,) + rest

    P = tuple(partitions(tuple(range(9))))
    assert len(P) == 280
    masks = tuple(combinations(range(9), 3))
    idx = {b:i for i,b in enumerate(masks)}
    parts = tuple(tuple(idx[b] for b in p) for p in P)
    D = tuple(sum(3-len({i//3 for i in masks[b]}) for b in p) for p in parts)
    neighbors = tuple(tuple(j for j,q in enumerate(parts) if len(set(p)&set(q))==1) for p in parts)

    def det(v,p):
        a,b,c=v
        return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%p

    for p, expected, expected_max in ((2,406,52),(3,27495,120)):
        vectors=tuple(v for v in product(range(p), repeat=3) if next((x for x in v if x),0)==1)
        bases=tuple(b for b in combinations(vectors,3) if det(b,p))
        n=worst=access=gap=0
        for A,B in combinations_with_replacement(bases,2):
            V=((1,0,0),(0,1,0),(0,0,1))+A+B
            valid=tuple(bool(det(tuple(V[i] for i in b),p)) for b in masks)
            ok=tuple(all(valid[b] for b in part) for part in parts)
            rainbow={i for i in range(len(P)) if ok[i] and D[i]==0}
            assert rainbow
            start=min(rainbow); seen={start}; todo=[start]
            while todo:
                u=todo.pop()
                for v in neighbors[u]:
                    if ok[v] and D[v]<=2 and v not in seen:
                        seen.add(v); todo.append(v)
            assert rainbow<=seen, (p,V,rainbow-seen)
            # Bottleneck path from a fixed rainbow root, including every valid partition.
            dist={start:0}; queue=[(0,start)]
            while queue:
                cost,u=heappop(queue)
                if cost!=dist[u]: continue
                for v in neighbors[u]:
                    if ok[v]:
                        new=max(cost,D[v])
                        if new<dist.get(v,10**9):
                            dist[v]=new; heappush(queue,(new,v))
            for j,v in enumerate(ok):
                if v:
                    assert j in dist and dist[j]<=D[j]+2,(p,V,P[j],dist.get(j),D[j])
                    access+=1
                    gap=max(gap,dist[j]-D[j])
            worst=max(worst,len(seen)); n+=1
        assert (n,worst)==(expected,expected_max),(p,n,worst)
        print(p,n,worst,access,gap)
