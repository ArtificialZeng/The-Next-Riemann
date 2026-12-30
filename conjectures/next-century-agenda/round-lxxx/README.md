# Round LXXX — Campaign XXVII Phase 3: direct paired-defect transfer

Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com

**Outcome C — Phase 3 complete; recommended for independent referee and
user benchmark-promotion review.** The exact frozen candidate
TwoDefectNormalForm remains open: no universal proof, represented
counterexample, or collapse to the unbounded conjunction is asserted.
The missing all-rank identical-basis theorem is now unconditional,
self-contained and kernel-verified. The main new result is a direct
paired-defect transport on actual valid PackState vertices, not an
assumed global signed-square graph theorem. It also gives a quantitative
diameter bound. A complementary exact field-uniform rank-five witness
rules out length-preserving path compression even in this solved
submodel. All reported finite computations are distinguished from
kernel theorems. No Master seat, core challenge, historical file, or
candidate allowance changes.

## 1. Model, falsifiers and exact theorem

All frozen definitions are used literally. A square basis tuple b is an
array of n Mathlib bases of an n-dimensional vector space over a field K.
PackState permutes the n² distinct labeled occurrences into n blocks.
packValid requires every block linearly independent. The nonnegative
color defect D is the sum of missing colors; D=0 is exactly rainbow,
D=1 cannot occur. A move repartitions two blocks preserving their full
union and all other slots. No rank deficit is allowed.

Phase 2's normalForm_failure_dichotomy reduces failure of the frozen
instance law exactly to either:

* a pair of rainbow endpoints in distinct components at D≤2; or
* a positive-defect P whose component at cap D(P)+2 includes no
  vertex of smaller defect.

For identical bases the following are now kernel theorems, with no
external connectivity premise:

    theorem latin_allRank_twoDefectNormalForm (K : Type u) [Field K] (n : ℕ) :
      instanceNormalForm (latinBases K n)

    latin_allRank_common_root_max
    latin_allRank_pair_path_bound
    latin_rainbows_connected_two
    latinNormalized_rainbows_counted
    latin_rainbows_counted
    latin_allRank_pair_path_counted

The first two give a common rainbow root with cap max(D(P),2), stronger
than the target D(P)+2. For arbitrary two valid endpoints the cap is
max(D(P),D(Q),2). The last two give at most 4n² actual two-block steps
between direction-normal rainbow endpoints and at most 4n²+2n for
arbitrary slot orderings, counting the two relabelings. The count
is an explicit inductive path length, not a proxy graph diameter.
More generally latin_allRank_pair_path_counted proves a real path with
length ≤4n²+D(P)+D(Q)+2n for any two valid endpoints, at exactly
the same cap max(D(P),D(Q),2); each normalized monotone descent takes
at most its initial defect many steps.

### Direct proof, no signed-cube premise

Normalize each block by the coordinate direction of its entries (the
frozen Phase 2 normalization is actual zero-defect-cost reindexing).
Each column of the resulting block-row / direction-column color
grid is a permutation, so an arbitrary subset of directions can be
swapped between two rows while retaining actual validity.

The paired profile P(r,s;a,b) is: row r is missing a and duplicates b,
row s is missing b and duplicates a, every other row contains each
color exactly once. For a≠b the profile has exact color defect two.
Equivalently its integer row counts are 1−[a]+[b], 1+[a]−[b]; the
same signed-count equation when a=b is a proper grid. This degenerate
case is physically allowed, not an improper signed state. Every
physical vertex is a permutation of the original labels.

Suppose a desired replacement in row r changes one duplicate b at
direction j into color c≠b, supplied by row t. The other entries of r
must remain fixed. If t=s, swap that direction and the new complementary
profile is P(r,s;a,c), proper if c=a. If t is a third row, consider the
directed graph with one indexed arc per column, from color in row s to
color in row t. Its divergences are +1 at a, −1 at b, zero elsewhere.
The forward-reachable-set cut forces a path from a to b. The exact
finite marked-prefix flow lemma latin_path_subset_marked_prefix
produces a set S with flow [a]−[b], and, if j∈S, a subset P⊆S\{j}
with flow [a]−[s(j)]. This removes the need to identify parallel edges
or assume a simple-graph approximation.

Swap s,t on S. The old companion s becomes proper; t becomes the
companion of r. If j∉S, t still holds c; swap r,t at j to finish.
If j∈S, set w to the original s(j). In this case the desired c has
moved to s, and t has w at j. Perform these four actual steps:

1. swap s,t on S;
2. swap r,t at j, putting w into r and changing the complementary
   profile to P(r,t;a,w), possibly proper if w=a;
3. swap t,s on the marked prefix P (which excludes j). On P, the
   orientations after step 1 are exactly the original s→t arcs,
   so its signed flow transfers the companion defect back to s;
4. swap r,s at j, now putting c into r.

The invariants are proved by integer row-count identities, not by
assuming the external JM lemma. The case w=a is treated by the signed
profile with coincident colors, so no third defect is introduced.
Every step has D≤2 and preserves all previously protected rows.
The theorem latinPair_replace_counted gives an actual protected
path with at most four steps. latinPair_replace_protected retains
the stronger relation (protected rows unchanged in every edge);
latinPair_replace forgets that extra constraint for the global bridge.

### Finite row-prefix induction

Fix a target proper grid. Work on one unprotected row r. If the
current row is proper but differs from target, choose a mismatched
cell, swap in its target color from its holder (not a protected row,
because the target column is a permutation and the prefix already
matches). This opens a complementary pair profile. The new duplicate
must occur at another cell that is not already correct: uniqueness
of target colors forbids both duplicate occurrences from matching.
Use the replacement lemma to correct that other cell. The holder
again lies outside protected rows. Each replacement strictly reduces
the finite mismatch cardinality of row r, never changes any other
cell of row r at its endpoint, and never changes protected rows even
temporarily. When mismatch is zero the pair-profile alternative is
impossible, because the target row is proper. Thus the entire grid
is again proper and r joins the protected set. Induction on the
remaining finite rows proves exact global rainbow connectivity.

Each correction costs ≤4 steps; there are at most n mismatch
corrections per row, at most n rows. The counted induction gives
4n², plus at most n slot-normalization moves at each endpoint.
A move here can swap an arbitrary subset of columns between two
blocks, so this bound should not be compared as an improvement over
the classical diameter measured in elementary signed-cube moves.
Finally apply the frozen unconditional all-rank monotone descent to
an arbitrary valid starting packing and the now-proved rainbow
connectivity. This proves the original literal instance formula.

Classical signed-square connectivity is credited to Jacobson–Matthews
(1996) and the constructive account of Aryapoor–Mahmoodian (2010)
in firewall.md. Unlike their signed-cube proof, this direct proof never
needs a negative matrix entry, does not invoke their global theorem,
and works with a protected pair of genuine defective rows throughout.
No claim of independent mathematical priority over all formulations.

### Exact independent transport replay

The independent Python script exhaustively checks the direction-normal
D=2 profiles at ranks 3 and 4 modulo first-column row relabel (18/576
states; 144/6,912 local correction calls), then seed 20261231 gives 1,000
randomized cyclic-isotopy profiles at each of ranks 5,6,9,12 and all
eligible correction choices. This exercises the genuinely nonempty
marked prefix case (663/814/2,594/3,513), not merely the one-edge case.
All asserts on literal column permutations, legal defect, protected
rows, endpoint correction, and exact paired profile pass. This is an
independent check of examples, not a substitute for the all-rank proof.

## 2. Bonus: genuinely non-identical common-flag basis tuples

CommonFlagAligned requires only a common ordered coordinate flag:
the j-th vector of each source basis has nonzero j-th coordinate and
zero coordinates of index greater than j. Coefficients at lower
coordinates can vary arbitrarily across source colors. The explicit
rank-two flagWitnessBases is non-identical over every field.

Every independent block contains at most k occurrences of levels <k:
project the corresponding linearly independent family to Fin k → K
and use zero extension into Fin n → K. Summing over all n blocks gives
exactly nk occurrences, since every original label is used once and
each source basis has k levels <k. Hence every block has exactly k
for each k. Taking consecutive differences gives exactly one of each
level. Conversely reindex by the distinct levels and use the
upper-triangular determinant, nonzero product of actual pivots.
This proves **pointwise equivalence of validity predicates** with the
identical-basis instance, then equality of bounded-step and full
bounded-path relations. In particular flagAligned_twoDefectNormalForm
and flagAligned_allRank_common_root_max hold unconditionally for all
n and every field, under the displayed common-flag hypothesis. This
is not an extension to arbitrary basis tuples.

## 3. Represented-matroid compression attack

Symmetric exchange controls one legal move; the Phase 2 plateau already
rules out strict one-step descent. Phase 3 proves a sharper exact
obstruction to length-preserving peak elimination.

The universal theorem rainbow_twoStep_no_new_peak says that a two-edge
path P→Q→R between rainbow endpoints either has rainbow Q or admits
a direct two-block move P→R. If the two touched pairs differ, their
intersection has at most one row. Any nonrainbow row of Q must lie
in both touched pairs; a single nonrainbow row contradicts global color
conservation. If the pairs coincide, compose their fixed-outside-slot
equalities to bypass Q. rainbow_twoStep_zero_compress is the corresponding
valid cap-zero result. Thus testing only two-step excursions from rainbow
endpoints would miss actual barriers.

The field-uniform rank-five example peakRankFive_shortest_vs_bounded is
more decisive. All vertices are true independent packings of identical
bases, with three active blocks and two fixed outer rainbow blocks.
Labels 0..24 refer to the original 5×5 occurrences. The active sets,
with the fixed outer blocks listed afterward, are:

    P  3 6 9 10 17 | 5 11 12 18 24 | 0 4 16 22 23 | 2 8 14 15 21 | 1 7 13 19 20
    Q  3 10 11 12 24 | 5 6 9 17 18 | 0 4 16 22 23 | same outer two
    R  3 10 11 12 24 | 0 6 9 18 22 | 4 5 16 17 23 | same outer two

The physical slot permutations are specified in the Lean module.
D(P)=D(R)=4, D(Q)=7. A direct P→R edge is impossible because all three
active blocks change. Every two-step intermediate must preserve one
active block from P and another from R, with the outer blocks unchanged.
If an outer block were touched then restored, the two touched pairs
could cover at most two active blocks. There is a unique disjoint
cross pair of active blocks; the remaining active block is consequently
forced by the fixed union. Hence every two-step intermediate has
exactly Q's block partition and D=7, exceeding max(endpoint D)+2=6.
Nevertheless the explicitly verified path P→L1→L2→R has defects
4→4→3→4. This is a sharp **same-length compression obstruction** and
not a counterexample to the normal form: a longer path exists, even
at cap4. It blocks the naïve global rerouting proof by successive
length-nonincreasing replacement of every high local peak, even in a
case whose full bounded normal form is now proved. It says nothing
about the existence of longer global detours in arbitrary matroids.

Both Rota and weak quadratic White remain necessary projections;
no reverse implication from the unrestricted conjunction has been
established. The missing degree 3≤k<r remains unchanged (Phase 2
bufferProjection_boundary34), and no claim of logical independence
is made.

## 4. Exact represented-square adversarial computations

### Method and limits

For each finite instance the label mask is injective on labeled
occurrences, even when vectors coincide. Every n-subset is tested
for linear independence using integer fraction-free elimination
(Bareiss). Over a prime field a determinant is nonzero exactly if it
is nonzero modulo the field characteristic; for Q the integer
determinant is checked for nonzero. All sampled input colors are
explicitly checked as bases. Row-swap parity in Bareiss elimination
is immaterial to the tested nonzero/divisibility predicate. The
integer products fit signed 64-bit arithmetic in these experiments:
the rank-four random rational shear generator performs at most
twelve one-column additions/subtractions; the two largest coordinate
magnitudes are bounded inductively by successive Fibonacci numbers,
hence the maximum is at most 377. A 3×3 minor is then bounded by
6·377³, so a difference of two products of such minors is below
2·(6·377³)² < 2^63. The paving matrix uses row magnitudes
1,15,225,3375, so any 3×3 minor is at most 6·15·225·3375,
also safely within that product bound. Every rank-five matrix in
these runs has entries of absolute value at most 4; its 4×4 minors
are bounded by 24·4⁴. No floating-point rank or determinant test is used.

Unordered block partitions are a valid quotient because swapping
whole block positions changes neither D nor validity and is itself
a two-block move. Each partition is encoded as the sorted block
masks, storing the first n−1 and recovering the last from the full
union. Pair moves enumerate every unordered complementary n-of-2n
split of the two selected blocks, with both actual bases checked.
The counters count repeated examined valid complementary splits
(including those rejected for exceeding a cap), not distinct graph
edges. Each full rank-four graph is independently enumerated
anchoring the least remaining label. Minimax Dijkstra starts at
one rainbow and computes the exact minimum maximum defect for every
valid partition. The maximum excess is relative to that root. Since
all rainbow endpoints have cap2, a common-root law would also imply
every valid start reaches any chosen rainbow within its cap, so a
fixed-root failure is a legitimate falsifier.

For rank five the rainbow-level attack enumerates all D=0 partitions
by exact backtracking. A complete D≤2 BFS from one rainbow covering
all enumerated rainbows is equivalent to all rainbows connecting
inside that sublevel. An independent recursion counting all valid
partitions at a specified defect cap additionally tests for
components containing only defective vertices. Equality with the
exhausted root-component count certifies no such hidden component.
This is not random sampling. Capped runs are explicitly labeled
incomplete: neither a failed heuristic nor a resource cap is a
refutation. Higher positive-defect slices are counted independently
and compared with complete BFS. For high-defect sampled starts,
the valid strict-descent or exact path certificates rule out a
trapped basin for those starts only. The tests do not exhaust all
rank-five matrices, all high-defect start states, or all ranks.

### Rank-four tests

Four cyclic/tight/double/signed shear families over F2/F3/F5/Q,
64 exact small-rainbow specimens selected from 3,200 elementary
column-shear samples (800 per field, seed 0xdec31226; all 64 have
24 rainbow partitions), 12 exact uniform-basis samples selected
from 1,600 inputs (400 per field, seed 0x17cf2026), nine explicit
non-Fano determinant-two and skew graphic/cographic instances,
and an independent adversarial D=0-disconnect filter.

The latter uses seed 0x5d182026, stopping after 12 binary instances
with more than one D=0 component among 279 sampled inputs. All twelve
have exact common-root excess two, with 214 rainbow vertices outside
their chosen zero-level component collectively. One especially
tight instance has 100 rainbows and root zero-component size one.
Every one of the twelve reaches all rainbows at cap2. It is not a
mere near-identical calibration. In the 101 completed graph scans
above, 4,023,060 valid partition instances and 290,339,796 full
minimax pair inspections were examined; maximum excess is two and
no positive-defect vertex requires excess. Repeated isomorphic or
field-labelled graphs are counted as separate tests, not claimed
combinatorially inequivalent.

An additional full rational nonuniform sparse-paving instance uses
columns (1,t,t²,t³−6·[t=3]), 0≤t<16, color c receiving t=c,c+4,c+8,c+12.
Every triple is independent by the first three Vandermonde rows. A
four-subset is dependent exactly when it contains 3 and the product
of the three differences (3−a)(3−b)(3−c) equals 6. These five
dependent blocks have pairwise intersection at most two, so the
matroid is sparse paving: the exact forbidden parameter tuples are
(0,1,2,3), (0,3,4,5), (1,3,4,6), (2,3,4,9), (2,3,5,6).
The 16 simple rank-four points cannot be binary (only 15 nonzero
binary projective points), so the example is nonregular.
There are exactly 2,598,750 valid partitions, independently counted
as 16!/(4!^4·4!)−5·12!/(4!^3·3!) because all forbidden blocks
contain 3. Full minimax enumeration reached all of them, with zero
excess at every defect and 542,823,750 valid pair inspections.
The exact complete cap2 slice has 255,312 states and 13,176
rainbows. Thus the full rank-four total is **102 graph instances,
6,621,810 valid partitions, 833,163,546 full-graph pair inspections**.

The non-Fano row with masks 3,5,6 has determinant magnitude two;
odd fields and Q retain it, unlike F2. Cographic K3,3 is represented
by the fundamental-cycle columns for chords (1,1),(1,2),(2,1),(2,2)
and five tree edges; skew sets are actual bases selected from that
matrix. Graphic K5 uses incidence columns with one vertex omitted.
The seed and exact basis arrays are in the executable code and
verification transcript.

### Rank-five targeted checks

Eight structured rank-five field-labelled cases have complete
independent cap2 counts and complete root components:

| Field / family | Rainbow count | Exact full cap2 component |
|---|---:|---:|
| F2 cyclic shear | 4,688 | 323,248 |
| F3 tight-flat | 1,344 | 106,944 |
| F5 double shear | 77,604 | 4,676,639 |
| Q signed shear | 58,278 | 3,792,868 |
| F5 tight-flat | 1,344 | 106,944 |
| Q tight-flat | 1,344 | 106,944 |
| F2 mixed-Fano + two coloops | 11,264 | 764,000 |
| F2 graphic K6 five stars | 326,016 | 13,153,536 |

These total **23,031,123** separate tested state instances and
**4,607,258,815** repeated valid-pair inspections (including the
local plateau probe). The tight-flat matrices
can give isomorphic validity graphs over the different fields; no
claim that all eight graphs are inequivalent. The K6 square consists of the five spanning stars centered at
vertices 1 through 5, with oriented incidence columns and vertex0
coordinate omitted. Its initial ten-million-state BFS was capped;
the enlarged fourteen-million-state run subsequently exhausted
the independently counted 13,153,536-state sublevel, all 326,016
rainbows, and 2,502,741,120 valid pair candidates. It is the completed
run, not the earlier partial search, included in the aggregate.
Every enumerated rainbow is reached; every defective D=2 vertex also belongs to the
same component. Independent higher shells certify full root
connectivity for F3 tight-flat D≤3 (481,344) and D≤4 (3,303,744),
F2 cyclic shear D≤3 (1,406,128), and F2 mixed-Fano D≤3
(3,344,432). These overlapping shells are not counted as additional
distinct vertices in the cap2 aggregate. The cyclic-shear D≤4
count is 8,991,328; the five-million-vertex BFS limit was reached,
and this case remains an explicitly incomplete shell test.

A genuine rank-five positive-defect plateau was found in the mixed
Fano family with colors (binary column masks)
(1,2,4,8,16), (1,2,7,8,16), (3,4,5,8,16), (1,3,5,8,16),
(2,4,7,8,16). The starting D=2 partition is:

    [3,7,14,16,17] [0,9,13,20,21] [4,6,11,18,22]
    [2,5,10,19,23] [1,8,12,15,24]

All 158 distinct neighboring valid repartitions are checked
independently: defect histogram 2:23, 3:26, 4:72, 5:22, 6:15.
There is no immediate lower-defect move, but an explicit length-two
path stays at defect two until reaching zero (see the independent
Python certificate). Complete component enumeration additionally
rules out a hidden trapped D=2 or D=3 basin in this exact square.
Forty seeded valid starts generated by random legal swaps from
the maximal-defect input partition for each of the eight families
also reached a rainbow by strict descent; those are path tests,
not universal claims about those large shells.


## 5. Reproducibility appendix

Embedded executable sources (save each indented block with the indicated
filename in a single scratch directory) preserve the strict repository
one-module/four-document scope. The C++ implementations use integer
operations, exact determinant nonzero tests, and labeled-mask tuples.
Their finite computations are not the Lean proofs. All fixed seeds
appear in the sources or command arguments. The exact selected
matrices are printed in verification.txt, including cases with equal
rainbow counts (cross-library sort tie orders may select a different
member of that same count class). Full output is logged in
verification.txt; the positive-slice and initial K6 capped cases are
explicitly marked incomplete. Run in a sufficiently large memory
environment, particularly the 13-million-state K6 BFS.


### phase3_sparse.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){return good.at(m);}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(good.count(a)&&good.count(U^a))out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(good.count(x)&&good.count(y)){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
     init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;auto result=closure(root,2,n==4?3000000:1000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }
    int main(int argc,char**argv){string select=argc>1?argv[1]:"all";
    if(select=="4"||select=="all"){family("cycle-shear",4,2,0);family("tight-flat",4,3,1);family("double-shear",4,5,2);family("signed-shear",4,0,3);}
    if(select=="5"||select=="all"){family("cycle-shear",5,2,0);family("tight-flat",5,3,1);family("double-shear",5,5,2);family("signed-shear",5,0,3);}
    return 0;}

### phase3_tight.cpp

    #define main sparse_main
    #include "phase3_sparse.cpp"
    #undef main
    #include <map>
    #include <limits>
    // Exact random labelled square screen: near-flat/unimodular basis rows
    // are generated by valid elementary column shear operations.
    struct Candidate{size_t rain; vector<array<int,5>> v;uint32_t seed;};
    vector<array<int,5>> make(int r,int f,int variant){
      vector<array<int,5>> W;
      for(int c=0;c<r;c++){
        vector<array<int,5>> cols(r);for(int j=0;j<r;j++)cols[j][j]=1;
        int steps=1+rnd()%(variant==0?4:variant==1?8:12);
        for(int k=0;k<steps;k++){
          int a=rnd()%r,b=rnd()%r;if(a==b)continue;
          int z=(rnd()&1)?1:-1;
          for(int i=0;i<r;i++){cols[a][i]+=z*cols[b][i];if(f){cols[a][i]%=f;if(cols[a][i]<0)cols[a][i]+=f;}}
        }
        W.insert(W.end(),cols.begin(),cols.end());
      }return W;
    }
    void printV(){for(auto v:V){cout<<"[";for(int j=0;j<n;j++)cout<<v[j]<<",";cout<<"]";}}
    int main(int argc,char**argv){
     int trials=argc>1?stoi(argv[1]):1000;
     n=4;rng=0xdec31226;
     for(int f:{2,3,5,0}){
      field=f;vector<Candidate>C;
      for(int i=0;i<trials;i++){
       auto seed=rng;V=make(n,f,i%3);init();P p;vector<K> rr;enumerate(ALL,p,rr,true,100000);
       if(rr.empty()){cout<<"NO RAINBOW field="<<f<<" seed="<<seed<<" V=";printV();cout<<endl;return 2;}
       C.push_back({rr.size(),V,seed});
      }
      sort(C.begin(),C.end(),[](auto&a,auto&b){return a.rain<b.rain;});
      cout<<"SCREEN field="<<f<<" trials="<<trials<<" min="<<C[0].rain<<" max="<<C.back().rain<<" count_le30="<<count_if(C.begin(),C.end(),[](auto &x){return x.rain<=30;})<<endl;
      // Analyze all 2..30-rainbow specimens if <=16; otherwise the 16 lowest,
      // plus least-count specimens even if threshold not reached.
      size_t kmax=min<size_t>(16,max<size_t>(4,count_if(C.begin(),C.end(),[](auto &x){return x.rain<=30;})));
      size_t total=0,rays=0,level=0;uint64_t sp=0;
      for(size_t i=0;i<kmax;i++){
        V=C[i].v;init();P p;vector<K> rr,all;enumerate(ALL,p,rr,true,100000);enumerate(ALL,p,all,false,3000000);
        assert(rr.size()==C[i].rain&&all.size()<=3000000);
        cout<<"TIGHT field="<<f<<" rank="<<n<<" seed="<<C[i].seed<<" rain="<<rr.size()<<" V=";printV();cout<<endl;
        splits=0;rank4(all,rr[0]);auto z=closure(rr[0],2,3000000);
        cout<<"CAP2 states="<<z.states<<" rainbow_visited="<<z.rainbows<<" complete="<<z.complete<<endl;
        if(!z.complete||z.rainbows!=rr.size())return 2;
        total+=all.size();rays+=rr.size();level+=z.states;sp+=splits;
      }
      cout<<"SUMMARY field="<<f<<" complete_instances="<<kmax<<" total_states="<<total<<" rainbows="<<rays<<" cap2_states="<<level<<" valid_pair_inspections="<<sp<<endl;
     }
    }

### phase3_uniform.cpp

    #define main sparse_main
    #include "phase3_sparse.cpp"
    #undef main
    #include <map>
    struct Sample{size_t rain;vector<array<int,5>> v;uint32_t seed;};
    vector<array<int,5>> uniform_bases(int r,int f){
     vector<array<int,5>> w; for(int c=0;c<r;c++){
      while(true){V=w;for(int j=0;j<r;j++){array<int,5>v{};while(true){for(int k=0;k<r;k++)v[k]=f?rnd()%f:(int)(rnd()%3)-1;if(any_of(v.begin(),v.begin()+r,[](int z){return z!=0;}))break;}V.push_back(v);}
        if(dt(((1u<<r)-1)<<(c*r))){w=V;break;}}
     }return w;
    }
    void pv(){for(auto v:V){cout<<"[";for(int j=0;j<n;j++)cout<<v[j]<<",";cout<<"]";}}
    int main(){n=4;rng=0x17cf2026;
     for(int f:{2,3,5,0}){field=f;vector<Sample> C;for(int k=0;k<400;k++){uint32_t s=rng;V=uniform_bases(n,f);init();P p;vector<K> rr;enumerate(ALL,p,rr,true,100000);if(rr.empty()){cout<<"REFUTATION no rainbow field="<<f<<" seed="<<s;pv();cout<<endl;return 2;}C.push_back({rr.size(),V,s});}
     sort(C.begin(),C.end(),[](auto &a,auto &b){return a.rain<b.rain;});cout<<"SCREEN uniform field="<<f<<" min="<<C.front().rain<<" max="<<C.back().rain<<" n="<<C.size()<<endl;
     for(int j=0;j<3;j++){V=C[j].v;init(); P p;vector<K> R,A;enumerate(ALL,p,R,true,100000);enumerate(ALL,p,A,false,3000000);cout<<"CASE uniform field="<<f<<" seed="<<C[j].seed<<" rain="<<R.size()<<" V=";pv();cout<<endl;
     splits=0;rank4(A,R[0]);auto c=closure(R[0],2,3000000);cout<<"CAP2 "<<c.states<<" "<<c.rainbows<<" complete="<<c.complete<<endl;assert(c.complete&&c.rainbows==R.size());}
     }}

### phase3_zero_hard.cpp

    #define main sparse_main
    #include "phase3_sparse.cpp"
    #undef main
    #include <map>
    struct Sample{size_t rain;vector<array<int,5>> v;uint32_t seed;};
    vector<array<int,5>> uniform_bases(int r,int f){
     vector<array<int,5>> w; for(int c=0;c<r;c++){
      while(true){V=w;for(int j=0;j<r;j++){array<int,5>v{};while(true){for(int k=0;k<r;k++)v[k]=f?rnd()%f:(int)(rnd()%3)-1;if(any_of(v.begin(),v.begin()+r,[](int z){return z!=0;}))break;}V.push_back(v);}
        if(dt(((1u<<r)-1)<<(c*r))){w=V;break;}}
     }return w;
    }
    void pv(){for(auto v:V){cout<<"[";for(int j=0;j<n;j++)cout<<v[j]<<",";cout<<"]";}}

    // Target hard zero-level components, not merely the smallest rainbow count.
    int main(){n=4;field=2;rng=0x5d182026;size_t tested=0,hard=0;
    for(int k=0;k<1200;k++){uint32_t s=rng;V=uniform_bases(n,field);init();P p;vector<K> allR;enumerate(ALL,p,allR,true,100000);assert(!allR.empty());tested++;auto z=closure(allR[0],0,3000000);assert(z.complete);
    if(z.rainbows==allR.size())continue;hard++;
    cout<<"HARD seed="<<s<<" rainbows="<<allR.size()<<" zero_component="<<z.rainbows<<" V=";pv();cout<<endl;
    auto c=closure(allR[0],2,3000000);cout<<"CAP2 states="<<c.states<<" rainbow_visited="<<c.rainbows<<" complete="<<c.complete<<endl;
    if(c.complete&&c.rainbows!=allR.size()){cout<<"OBSTRUCTION disconnected rainbow"<<endl;return 2;}
    vector<K> A;enumerate(ALL,p,A,false,3000000);assert(A.size()<=3000000);splits=0;rank4(A,allR[0]);
    if(hard>=12)break;
    }
    cout<<"SUMMARY tested="<<tested<<" hard="<<hard<<" seed_initial=0x5d182026"<<endl;
    }

### phase3_structures.cpp

    #define main sparse_main
    #include "phase3_sparse.cpp"
    #undef main
    array<int,5> maskvec(int x){array<int,5>v{};for(int i=0;i<n;i++)v[i]=(x>>i)&1;return v;}
    vector<array<int,5>> sampled_bases(vector<array<int,5>> pool){
     vector<array<int,5>> w;for(int c=0;c<n;c++){while(true){V=w;vector<int>ix;while(ix.size()<(size_t)n){int i=rnd()%pool.size();if(find(ix.begin(),ix.end(),i)==ix.end())ix.push_back(i);}for(int i:ix)V.push_back(pool[i]);if(dt(((1u<<n)-1)<<(c*n))){w=V;break;}}}return w;
    }
    void run4(string name){
     init();P p;vector<K> R,A;enumerate(ALL,p,R,true,100000);enumerate(ALL,p,A,false,3000000);assert(!R.empty()&&A.size()<=3000000);
     cout<<"CASE "<<name<<" field="<<field<<" seed="<<rng<<" rain="<<R.size()<<" V=";for(auto v:V){cout<<"[";for(int j=0;j<n;j++)cout<<v[j]<<",";cout<<"]";}cout<<endl;
     splits=0;rank4(A,R[0]);auto cl=closure(R[0],2,3000000);cout<<"CAP2 states="<<cl.states<<" rainbow_visited="<<cl.rainbows<<" complete="<<cl.complete<<endl;
     assert(cl.complete&&cl.rainbows==R.size());
    }
    int main(){
     n=4;rng=0x12e32026;
     // Characteristic-sensitive Fano/non-Fano lift of all seven nonzero binary vectors, plus coloop.
     for(int f:{3,5,0}){field=f;V.clear();for(int x:{1,2,4,8,3,5,6,8,1,3,7,8,2,4,7,8})V.push_back(maskvec(x));run4("non-Fano-det2-coloop");}
     field=2;vector<array<int,5>> pool;
     // K3,3 fundamental cycles for chords (left,right in {1,2}).
     // Five tree edges masks: 15,5,10,3,12, four chord masks 1,2,4,8.
     for(int x:{15,5,10,3,12,1,2,4,8})pool.push_back(maskvec(x));
     for(int i=0;i<3;i++){V=sampled_bases(pool);run4("cographic-K33-skew");}
     // K5 incidence vectors, remove vertex0 coordinate.
     pool.clear();for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){array<int,5>v{};if(a)v[a-1]=1;if(b)v[b-1]=-1;pool.push_back(v);}
     for(int i=0;i<3;i++){V=sampled_bases(pool);run4("graphic-K5-skew");}
    }

### phase3_sparse_full_fast.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){return good.at(m);}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(good.count(a)&&good.count(U^a))out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(good.count(U)&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return good.count(U)&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(good.count(x)&&good.count(y)){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
     init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;uint64_t totalcap2=countCap(ALL,2,30000000);cout<<"CAP2 total_valid="<<totalcap2<<" exact="<<(totalcap2<=30000000)<<"\n";auto result=closure(root,2,n==4?3000000:10000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.states!=totalcap2)cout<<"HIDDEN cap2 positive components="<<totalcap2-result.states<<" states\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }
    int main(int argc,char**argv){string select=argc>1?argv[1]:"all";
    if(select=="4"||select=="all"){family("cycle-shear",4,2,0);family("tight-flat",4,3,1);family("double-shear",4,5,2);family("signed-shear",4,0,3);}
    if(select=="5"||select=="all"){family("cycle-shear",5,2,0);family("tight-flat",5,3,1);family("double-shear",5,5,2);family("signed-shear",5,0,3);}
    return 0;}

### phase3_tight_extra.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){return good.at(m);}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(good.count(a)&&good.count(U^a))out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(good.count(U)&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return good.count(U)&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(good.count(x)&&good.count(y)){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void runPrepared(string name){ init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;uint64_t totalcap2=countCap(ALL,2,30000000);cout<<"CAP2 total_valid="<<totalcap2<<" exact="<<(totalcap2<=30000000)<<"\n";auto result=closure(root,2,n==4?3000000:10000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.states!=totalcap2)cout<<"HIDDEN cap2 positive components="<<totalcap2-result.states<<" states\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
    runPrepared(name);
    }

    int main(){
    family("tight-flat",5,5,1);family("tight-flat",5,0,1);
    n=5;field=2;V.clear();for(int c=1;c<=5;c++)for(int j=0;j<=5;j++)if(j!=c){array<int,5>v{};v[c-1]=1;if(j)v[j-1]=-1;V.push_back(v);}runPrepared("graphic-K6-five-stars");
    return 0;}

### phase3_plateau_lift.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){return good.at(m);}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(good.count(a)&&good.count(U^a))out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(good.count(U)&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return good.count(U)&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;static bool printed=false;for(size_t i=0;i<Q.size();i++){
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;
     if(cap==2&&lowerThan<0&&d==2&&!printed){
       bool escape=neighbors(k,1,[&](K,int){return true;});
       if(!escape){printed=true;cout<<"CAP2 strict-local plateau witness";print(k);cout<<"\n";}
     }
     if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(good.count(x)&&good.count(y)){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void runPrepared(string name){ init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;uint64_t totalcap2=countCap(ALL,2,30000000);cout<<"CAP2 total_valid="<<totalcap2<<" exact="<<(totalcap2<=30000000)<<"\n";auto result=closure(root,2,n==4?3000000:10000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.states!=totalcap2)cout<<"HIDDEN cap2 positive components="<<totalcap2-result.states<<" states\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
    runPrepared(name);
    }

    int main(){
    n=5;field=2;V.clear();int rows[5][3]={{1,2,4},{1,2,7},{3,4,5},{1,3,5},{2,4,7}};
    for(int c=0;c<5;c++){for(int x:rows[c]){array<int,5>v{};for(int j=0;j<3;j++)v[j]=(x>>j)&1;V.push_back(v);}array<int,5>u{};u[3]=1;V.push_back(u);u={};u[4]=1;V.push_back(u);}runPrepared("Fano-plateau-lift");
    return 0;}

### phase3_positive_slices.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){return good.at(m);}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(good.count(a)&&good.count(U^a))out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(good.count(U)&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return good.count(U)&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(good.count(x)&&good.count(y)){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
     init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     for(int cap:{3,4}){
     uint64_t total=countCap(ALL,cap,30000000);
     cout<<"CAP"<<cap<<" total_valid="<<total<<" exact="<<(total<=30000000)<<"\n";
     uint64_t before=splits;auto R=closure(root,cap,5000000);
     cout<<"CAP"<<cap<<" reachable="<<R.states<<" complete="<<R.complete<<" rainbow_visited="<<R.rainbows<<" pair-valid-splits="<<splits-before<<"\n";
     if(R.complete&&R.states!=total)cout<<"HIDDEN cap="<<cap<<" unreached="<<total-R.states<<"\n";
    }

    }
    int main(){family("tight-flat",5,3,1);family("cycle-shear",5,2,0);return 0;}

### phase3_fano_cap3.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;vector<int8_t> gd;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){assert(gd[m]>=0);return gd[m];}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();gd.assign(ALL+1,-1);paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);gd[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(gd[a]>=0&&gd[U^a]>=0)out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(gd[U]>=0&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return gd[U]>=0&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){if(i&&i%1000000==0)cerr<<"progress "<<i<<" "<<Q.size()<<"\n";
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(gd[x]>=0&&gd[y]>=0){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void runPrepared(string name){ init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     int cap=3;uint64_t total=countCap(ALL,cap,10000000);cout<<"CAP3 total_valid="<<total<<" exact="<<(total<=10000000)<<"\n";
    uint64_t before=splits;auto result=closure(root,3,7000000);
    cout<<"CAP3 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";
    if(result.complete&&result.states!=total)cout<<"HIDDEN positive D3 components="<<total-result.states<<"\n";

    }void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
    runPrepared(name);
    }

    int main(){n=5;field=2;V.clear();int rows[5][3]={{1,2,4},{1,2,7},{3,4,5},{1,3,5},{2,4,7}};for(int c=0;c<5;c++){for(int x:rows[c]){array<int,5>v{};for(int j=0;j<3;j++)v[j]=(x>>j)&1;V.push_back(v);}array<int,5>u{};u[3]=1;V.push_back(u);u={};u[4]=1;V.push_back(u);}runPrepared("Fano-plateau-lift");return 0;}

### phase3_paving.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;vector<int8_t> gd;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){assert(gd[m]>=0);return gd[m];}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();gd.assign(ALL+1,-1);paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);gd[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(gd[a]>=0&&gd[U^a]>=0)out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(gd[U]>=0&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return gd[U]>=0&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){if(i&&i%1000000==0)cerr<<"progress "<<i<<" "<<Q.size()<<"\n";
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(gd[x]>=0&&gd[y]>=0){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void runPrepared(string name){ init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;uint64_t totalcap2=countCap(ALL,2,30000000);cout<<"CAP2 total_valid="<<totalcap2<<" exact="<<(totalcap2<=30000000)<<"\n";auto result=closure(root,2,n==4?3000000:14000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.states!=totalcap2)cout<<"HIDDEN cap2 positive components="<<totalcap2-result.states<<" states\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
    runPrepared(name);
    }

    int main(){n=4;field=0;V.clear();for(int c=0;c<4;c++)for(int j=0;j<4;j++){int t=c+4*j;array<int,5>v{};v[0]=1;v[1]=t;v[2]=t*t;v[3]=t*t*t-(t==3?6:0);V.push_back(v);}runPrepared("rational-near-Vandermonde-sparse-paving");return 0;}

### phase3_k6_full.cpp

    #include <algorithm>
    #include <array>
    #include <cassert>
    #include <cstdint>
    #include <iostream>
    #include <queue>
    #include <string>
    #include <unordered_map>
    #include <unordered_set>
    #include <vector>
    using namespace std;using K=__uint128_t;using M=uint32_t;using P=vector<M>;
    struct KH{size_t operator()(K k)const{return (uint64_t)k^((uint64_t)(k>>64)*0x9e3779b97f4a7c15ULL);}};
    int n,field,shift;M ALL;vector<array<int,5>> V;uint32_t rng=0x80b4d2e7;
    unsigned rnd(){rng=1664525u*rng+1013904223u;return rng>>16;}
    int pc(M m){return __builtin_popcount(m);}
    vector<int> bits(M m){vector<int>x;for(;m;m&=m-1)x.push_back(__builtin_ctz(m));return x;}
    uint64_t splits=0;
    int dt(M m){long long A[5][5]={},den=1;auto v=bits(m);for(int i=0;i<n;i++)for(int j=0;j<n;j++)A[i][j]=V[v[j]][i];
    for(int j=0;j<n-1;j++){int k=j;while(k<n&&!A[k][j])k++;if(k==n)return 0;if(k!=j)for(int l=j;l<n;l++)swap(A[k][l],A[j][l]);for(k=j+1;k<n;k++)for(int l=j+1;l<n;l++){long long t=A[k][l]*A[j][j]-A[k][j]*A[j][l];assert(t%den==0);A[k][l]=t/den;}for(k=j+1;k<n;k++)A[k][j]=0;den=A[j][j];}
    long long d=A[n-1][n-1];return field?d%field!=0:d!=0;}
    unordered_map<M,int> good;vector<int8_t> gd;
    unordered_map<M,vector<M>> paircache;
    vector<vector<M>> byfirst;
    int D(M m){assert(gd[m]>=0);return gd[m];}
    int D(const P&p){int d=0;for(M m:p)d+=D(m);return d;}
    K key(P p){sort(p.begin(),p.end());K k=0;for(int i=0;i<n-1;i++)k=(k<<shift)|p[i];return k;}
    P decode(K k){P p(n);M U=0;for(int i=n-2;i>=0;i--){p[i]=(M)(k&ALL);U|=p[i];k>>=shift;}p[n-1]=ALL^U;return p;}
    void print(K k){auto p=decode(k);cout<<" P=";for(M m:p){cout<<"[";for(int i:bits(m))cout<<i<<",";cout<<"]";}cout<<" D="<<D(p);}
    void init(){shift=n*n;ALL=(1u<<shift)-1;good.clear();gd.assign(ALL+1,-1);paircache.clear();byfirst.assign(shift,{});
    M x=(1u<<n)-1;for(;x<=ALL;){if(dt(x)){int c=0;for(int i:bits(x))c|=1<<(i/n);good[x]=n-pc(c);gd[x]=n-pc(c);byfirst[__builtin_ctz(x)].push_back(x);}M q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    for(int c=0;c<n;c++)assert(good.count(((1u<<n)-1)<<(c*n)));
    }
    const vector<M>& pairmoves(M U){auto it=paircache.find(U);if(it!=paircache.end())return it->second;
    vector<M>out;auto I=bits(U);unsigned x=(1u<<n)-1;for(;x<(1u<<(2*n));){if(x&1){M a=0;for(int j=0;j<2*n;j++)if(x>>j&1)a|=1u<<I[j];if(gd[a]>=0&&gd[U^a]>=0)out.push_back(a);}unsigned q=x&-x,r=x+q;x=(((r^x)>>2)/q)|r;}
    return paircache.emplace(U,move(out)).first->second;}
    template<class F> bool neighbors(K k,int cap,F visit){P p=decode(k);int d=D(p);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){M u=p[i]|p[j];int rest=d-D(p[i])-D(p[j]);for(M a:pairmoves(u)){++splits;M b=u^a;int c=rest+D(a)+D(b);if(c>cap)continue;P q=p;q[i]=a;q[j]=b;K kk=key(q);if(kk!=k&&visit(kk,c))return true;}}return false;}
    void enumerate(M U,P&p,vector<K>&out,bool rainbow,size_t cap){if(out.size()>cap)return;if(!U){out.push_back(key(p));return;}if(pc(U)==n){if(gd[U]>=0&&(!rainbow||D(U)==0)){p.push_back(U);out.push_back(key(p));p.pop_back();}return;}int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&(!rainbow||D(b)==0)){p.push_back(b);enumerate(U^b,p,out,rainbow,cap);p.pop_back();}}
    uint64_t countCap(M U,int cap,uint64_t limit){if(!U)return 1;if(pc(U)==n)return gd[U]>=0&&D(U)<=cap;if(pc(U)==2*n){uint64_t cnt=0;for(M a:pairmoves(U))cnt+=(D(a)+D(U^a)<=cap);return cnt;}uint64_t r=0;int i=__builtin_ctz(U);for(M b:byfirst[i])if((b&U)==b&&D(b)<=cap){r+=countCap(U^b,cap-D(b),limit);if(r>limit)return r;}return r;}
    struct Closure{size_t states,rainbows;bool complete,lower;};
    Closure closure(K start,int cap,size_t limit,int lowerThan=-1){unordered_set<K,KH> seen{start};vector<K>Q{start};size_t nr=0;bool lower=false;for(size_t i=0;i<Q.size();i++){if(i&&i%1000000==0)cerr<<"progress "<<i<<" "<<Q.size()<<"\n";
     K k=Q[i];int d=D(decode(k));if(d==0)nr++;if(lowerThan>=0&&d<lowerThan){lower=true;return {seen.size(),nr,false,true};}
     bool stop=neighbors(k,cap,[&](K q,int nd){if(seen.insert(q).second){Q.push_back(q);if(Q.size()>limit)return true;}return false;});if(stop)return {seen.size(),nr,false,false};}
     return {seen.size(),nr,true,lower};}
    void rank4(vector<K>&all, K root){unordered_map<K,int,KH>dist{{root,0}};vector<vector<K>>Q(n*n+1);Q[0].push_back(root);int maxgap=0;size_t posgap=0,gaprain=0,processed=0;uint64_t b=splits;
    for(int c=0;c<=n*n;c++)while(!Q[c].empty()){K k=Q[c].back();Q[c].pop_back();if(dist[k]!=c)continue;processed++;int d=D(decode(k));int g=c-d;maxgap=max(maxgap,g);if(g>0){if(d==0)gaprain++;else posgap++;}
     if(g>2){cout<<"OBSTRUCTION fixed root candidate";print(k);cout<<" bottleneck="<<c<<"\n";exit(2);}
     neighbors(k,n*n,[&](K q,int nd){int nc=max(c,nd);auto it=dist.find(q);if(it==dist.end()||nc<it->second){dist[q]=nc;Q[nc].push_back(q);}return false;});}
     cout<<"FULL states="<<all.size()<<" reached="<<processed<<" maxgap="<<maxgap<<" rainbowgap="<<gaprain<<" positivegap="<<posgap<<" pair-valid-splits="<<splits-b<<"\n";assert(all.size()==processed);}
    P mono(){P p;for(int c=0;c<n;c++)p.push_back(((1u<<n)-1)<<(c*n));return p;}
    K random_start(){P p=mono();for(int t=0;t<100;t++){int i=rnd()%n,j=rnd()%n;if(i==j)continue;auto a=bits(p[i]),b=bits(p[j]);M f=(1u<<a[rnd()%n])|(1u<<b[rnd()%n]);M x=p[i]^f,y=p[j]^f;if(gd[x]>=0&&gd[y]>=0){p[i]=x;p[j]=y;}}return key(p);}
    void local_traps(int trials){int minima=0,closed=0,escapes=0,incomplete=0;for(int t=0;t<trials;t++){K k=random_start();int d=D(decode(k));while(d>0){K best=k;int bd=d;neighbors(k,d-1,[&](K q,int nd){if(nd<bd){best=q;bd=nd;}return false;});if(best==k)break;k=best;d=bd;}
     if(d==0)continue;minima++;auto r=closure(k,d,100000,d);if(r.lower){escapes++;continue;}if(!r.complete){incomplete++;continue;}closed++;cout<<"TRAPPED cap="<<d<<" component="<<r.states;print(k);cout<<"\n";auto s=closure(k,d+2,300000,d);cout<<"PLUS2 component="<<s.states<<" complete="<<s.complete<<" reaches_lower="<<s.lower<<"\n";if(s.complete&&!s.lower){cout<<"OBSTRUCTION positive-defect closed component\n";exit(2);}}
     cout<<"LOCAL trials="<<trials<<" strict_minima="<<minima<<" plateau_escape="<<escapes<<" closed="<<closed<<" incomplete="<<incomplete<<"\n";}
    void runPrepared(string name){ init();splits=0;cout<<"CASE "<<name<<" n="<<n<<" field="<<field<<" basis="<<good.size()<<" seed="<<rng<<" V=";for(auto v:V){cout<<"[";for(int i=0;i<n;i++)cout<<v[i]<<",";cout<<"]";}cout<<"\n";
     P p;vector<K>rain;enumerate(ALL,p,rain,true,3000000);if(rain.empty()){cout<<"NO RAINBOW\n";exit(2);}cout<<"RAINBOW count="<<rain.size()<<" exact="<<(rain.size()<=3000000)<<"\n";
     K root=rain[0];if(n==4){vector<K>all;enumerate(ALL,p,all,false,3000000);assert(all.size()<=3000000);rank4(all,root);}
     uint64_t before=splits;uint64_t totalcap2=countCap(ALL,2,30000000);cout<<"CAP2 total_valid="<<totalcap2<<" exact="<<(totalcap2<=30000000)<<"\n";auto result=closure(root,2,n==4?3000000:14000000);cout<<"CAP2 states="<<result.states<<" rainbow_visited="<<result.rainbows<<" complete="<<result.complete<<" pair-valid-splits="<<splits-before<<"\n";if(result.complete&&result.states!=totalcap2)cout<<"HIDDEN cap2 positive components="<<totalcap2-result.states<<" states\n";if(result.complete&&result.rainbows!=rain.size()){cout<<"OBSTRUCTION multiple cap2 rainbow components\n";exit(2);}if(n==5)local_traps(40);
    }void family(string name,int r,int f,int variant){n=r;field=f;V.clear();
    for(int c=0;c<n;c++)for(int i=0;i<n;i++){array<int,5>v{};v[i]=1;
     if(variant==0){if(i==c)v[(c+1)%n]=1;}
     if(variant==1){if(i==n-1&&c<n-1)v[c]=1;if(i==c&&c<n-2)v[c+1]=-1;}
     if(variant==2){if(i==c)v[(c+1)%n]=2; if(i==(c+2)%n)v[(c+3)%n]=1;}
     if(variant==3){if(i==c)v[(c+1)%n]= f==5?4:2; if(i==(c+1)%n)v[(c+2)%n]=-1;}
     V.push_back(v);}
    runPrepared(name);
    }

    int main(){
    n=5;field=2;V.clear();for(int c=1;c<=5;c++)for(int j=0;j<=5;j++)if(j!=c){array<int,5>v{};v[c-1]=1;if(j)v[j-1]=-1;V.push_back(v);}runPrepared("graphic-K6-five-stars");
    return 0;}

### phase3_plateau_witness.py

    #!/usr/bin/env python3
    from itertools import combinations
    from collections import Counter,deque
    V=(1,2,4,8,16,1,2,7,8,16,3,4,5,8,16,1,3,5,8,16,2,4,7,8,16)
    P=tuple(sorted(((3,7,14,16,17),(0,9,13,20,21),(4,6,11,18,22),(2,5,10,19,23),(1,8,12,15,24))))
    def valid(b):
        piv={}
        for i in b:
            x=V[i]
            while x:
                j=x.bit_length()-1
                if j not in piv:piv[j]=x;break
                x^=piv[j]
            else:return False
        return True
    def defect(P):return sum(5-len({i//5 for i in b}) for b in P)
    def moves(P):
        out=set()
        for i,j in combinations(range(5),2):
            U=sorted(P[i]+P[j])
            for c in combinations(U[1:],4):
                a=(U[0],)+c;b=tuple(x for x in U if x not in a)
                if not valid(a) or not valid(b):continue
                Q=tuple(sorted([a,b]+[P[k] for k in range(5) if k not in (i,j)]))
                if Q!=P:out.add(Q)
        return out
    assert sorted(sum(map(list,P),[]))==list(range(25)) and all(map(valid,P)) and defect(P)==2
    M=moves(P);hist=Counter(map(defect,M));assert min(hist)>=2
    seen={P:None};Q=deque([P])
    while Q:
        u=Q.popleft()
        if defect(u)==0:
            path=[]
            while u is not None:path.append(u);u=seen[u]
            break
        for v in sorted(moves(u)):
            if defect(v)<=2 and v not in seen:seen[v]=u;Q.append(v)
    else:raise AssertionError("no rainbow")
    print("local_minimum_neighbors",sorted(hist.items()),"total",len(M),"path_length",len(path)-1)
    for s in path[::-1]:print(defect(s),s)

### phase3_latin_transfer.py

    # Exact finite replay of direct paired-defect transfer, independent of Lean.
    from itertools import permutations,product
    from collections import Counter,deque

    def D(p):
     n=len(p)
     return sum(n-len(set(r)) for r in p)
    def sw(p,r,s,S):
     q=list(map(list,p))
     for j in S:q[r][j],q[s][j]=q[s][j],q[r][j]
     return tuple(map(tuple,q))
    def col_ok(p):
     n=len(p);return all(len({p[r][j] for r in range(n)})==n for j in range(n))
    def proper(p):return D(p)==0
    def prof(p,r,s,a,b):
     n=len(p)
     return r!=s and a!=b and all(
      p[t].count(z)==(1-(z==a)+(z==b) if t==r else 1+(z==a)-(z==b) if t==s else 1)
      for t in range(n) for z in range(n))
    def path(p,s,t,a,b):
     Q=deque([a]);seen={a:None}
     while Q:
      x=Q.popleft()
      if x==b:break
      for j,(u,v) in enumerate(zip(p[s],p[t])):
       if x==u and v not in seen:
        seen[v]=(x,j);Q.append(v)
     assert b in seen
     S=[];x=b
     while x!=a:
      x,j=seen[x];S.append(j)
     return S[::-1]
    def replace(p,r,s,a,b,j,c,t):
     assert prof(p,r,s,a,b) and p[r][j]==b and t!=r and p[t][j]==c and c!=b
     if t==s:
      out=[sw(p,r,s,[j])];kind='direct'
     else:
      S=path(p,s,t,a,b);p1=sw(p,s,t,S)
      if j not in S:
       out=[p1,sw(p1,r,t,[j])];kind='ordinary'
      else:
       P=S[:S.index(j)];p2=sw(p1,r,t,[j]);p3=sw(p2,t,s,P)
       out=[p1,p2,p3,sw(p3,r,s,[j])];kind='marked_start' if not P else 'marked_prefix'
     q=out[-1];assert all(col_ok(z) and D(z)<=2 for z in out)
     assert all(z[i]==p[i] for z in out for i in range(len(p)) if i not in [r,s,t])
     assert q[r][j]==c and all(q[r][k]==p[r][k] for k in range(len(p)) if k!=j)
     assert proper(q) if c==a else any(prof(q,r,u,a,c) for u in range(len(p)))
     return out,kind
    for n in (3,4):
     R=range(n);P=list(permutations(R));stat=Counter();allP=0
     for cols in product(P,repeat=n-1):
      p=tuple(zip(tuple(R),*cols))
      if D(p)!=2:continue
      allP+=1
      for r,s in permutations(R,2):
       a=next((x for x in R if p[r].count(x)==0),None)
       b=next((x for x in R if p[r].count(x)==2),None)
       if a is None or b is None or not prof(p,r,s,a,b):continue
       for j in R:
        if p[r][j]!=b:continue
        for t in R:
         if t==r:continue
         _,kind=replace(p,r,s,a,b,j,p[t][j],t);stat[kind]+=1
     print('LATIN exact paired transfer',n,'D2 states',allP,dict(stat),'total',sum(stat.values()))
    import random
    rng=random.Random(20261231)
    for n in (5,6,9,12):
     stat=Counter();R=range(n)
     for _ in range(1000):
      A=list(R);B=list(R);C=list(R)
      rng.shuffle(A);rng.shuffle(B);rng.shuffle(C)
      p=tuple(tuple(C[(A[i]+B[j])%n] for j in R) for i in R)
      r,s=rng.sample(list(R),2);j=rng.randrange(n);a,b=p[r][j],p[s][j]
      p=sw(p,r,s,[j])
      for _ in range(3):
       t=rng.choice([t for t in R if t not in (r,s)])
       p=sw(p,s,t,path(p,s,t,a,b));s=t
      assert prof(p,r,s,a,b)
      for j in R:
       if p[r][j]!=b:continue
       for t in R:
        if t==r:continue
        _,kind=replace(p,r,s,a,b,j,p[t][j],t);stat[kind]+=1
     print('LATIN seeded paired transfer',n,dict(stat),'total',sum(stat.values()))

### Replay

    for name in phase3_sparse phase3_tight phase3_uniform phase3_zero_hard phase3_structures phase3_sparse_full_fast phase3_tight_extra phase3_plateau_lift phase3_positive_slices phase3_fano_cap3 phase3_paving phase3_k6_full; do
      g++ -O3 -std=c++17 "$name.cpp" -o "$name"
    done
    ./phase3_sparse 4
    ./phase3_tight 800
    ./phase3_uniform
    ./phase3_zero_hard
    ./phase3_structures
    ./phase3_sparse_full_fast 5
    ./phase3_tight_extra
    ./phase3_plateau_lift
    ./phase3_positive_slices
    ./phase3_fano_cap3
    ./phase3_paving
    ./phase3_k6_full
    python3 phase3_plateau_witness.py
    python3 phase3_latin_transfer.py

For the package, from lean4_challenge run lake build followed by
python3 audit_spec.py --kernel and sha256sum -c SHA256SUMS (or
shasum -a 256 -c SHA256SUMS on macOS).


### Exact logged-matrix replay, independent of C++ sort ties

For a specific rank-four CASE, HARD or TIGHT line in verification.txt,
extract field (0 means Q) and the 64 ordered signed integers following
V=, then send them whitespace-separated to this driver. For example,
the first uniform CASE reproduces a 13,824-partition full graph.

### phase3_replay_logged.cpp

    #define main sparse_main
    #include "phase3_sparse.cpp"
    #undef main
    // Replay one exact rank-four matrix from a V=[...] transcript, independent of sort ties.
    int main(){n=4;if(!(cin>>field))return 1;V.assign(16,{});
     for(int c=0;c<16;c++)for(int i=0;i<4;i++)if(!(cin>>V[c][i]))return 1;
     init();P p;vector<K> R,A;enumerate(ALL,p,R,true,100000);enumerate(ALL,p,A,false,3000000);
     assert(!R.empty()&&A.size()<=3000000);splits=0;rank4(A,R[0]);auto z=closure(R[0],2,3000000);
     cout<<"CAP2 states="<<z.states<<" rainbow_visited="<<z.rainbows<<" complete="<<z.complete<<endl;
     assert(z.complete&&z.rainbows==R.size());
    }


    g++ -O3 -std=c++17 phase3_replay_logged.cpp -o phase3_replay_logged
    # Feed the selected field and 64 integers on stdin.
