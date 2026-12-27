# CFDA Phase 2: exact finite-field audit and the weighted subfield obstruction

## 1. Statement of the new obstruction

We use the notation of Round XXIX. Let K=F_q with q=2^d, let A be N distinct marked points, and let Q=q+1−N. For a subset of h marked coordinates, denote its unnormalized signed parity sum by W. The individual-character bound is

    |W| ≤ 2(h−1)√q + N−h.                         (1)

The new result concerns actual distinct simple poles, not an unrelated small-bias source.

**Weighted quadratic-subfield theorem.** Let q=s², s=2^m, m≥2, and H=F_s⊂K. There is an explicit (3m−1)-dimensional F₂ family of residue vectors on H with exact zero parity on their native good domain, excluding only their nonzero-residue poles. Every nonzero vector has either s or s−1 poles, and exactly s(s/2−1) vectors have s−1 poles. Hence N=s−1 suffices for an exact parity distinguisher with acceptance gap 1/2 and O(s) gates. All nonzero-residue poles are simple and distinct; the corresponding simultaneous cover still has full geometric elementary abelian monodromy.

Proof. Let D(X)=X^s+X and take

    R(X)=c+bX+aX^{s/2}, a,b∈H, c∈K,
    c+c^s=a², Tr_{H/F₂}(b)=0.

The rational function R/D is proper and its residue at t∈H is exactly R(t), since D'=1. Thus R/D=Σ_{t∈H} R(t)/(X−t), omitting zero residues. For x∈K\H, z=x+x^s belongs to H×. Since D(x^s)=D(x)=z, summing the two conjugates yields

    Tr_{K/H}(R(x)/D(x)) = a²/z + b + a z^{s/2−1}.

On H×, (a z^{s/2−1})²=a²/z. Taking Tr_{H/F₂} cancels these two terms, and the b term has trace zero by assumption. At infinity R/D tends to zero. If a≠0 then c∉H, so R(t)≠0 for all t∈H. If a=0 then c∈H and R is linear; if b≠0 it has exactly one root t₀ and R/D extends there with value b, since D'=1, which has absolute trace zero. If b=0 and R≠0 all s residues are nonzero. This proves the exact parity claim on every relevant point.

The condition c+c^s=a² is a surjective relative-trace equation with s choices of c for each a; b has s/2 choices. Therefore the family has (s)(s)(s/2)=2^{3m−1} elements and is an F₂ vector space. The degree of R is less than s, so restriction to H is injective. Vectors supported on s−1 poles arise exactly from a=0,b≠0,Tr_H(b)=0, and arbitrary c∈H, totaling s(s/2−1). Geometric monodromy follows from the simple-pole obstruction to any nonempty rational Artin–Schreier relation. □

The smallest explicit instance of the family is R=bX with nonzero b∈ker Tr_H. Its poles are H\{0}; the unweighted theorem in Round XXIX had s poles, so this genuinely improves the explicit collapse threshold by one. This is not a counterexample to CFDA's asymptotic interior N≤2^{√d}, since 2^{d/2}−1 remains far larger. It is stronger than merely dropping one existing pole while attaching no weights: the residues are essential.

**Necessary threshold, with the total puncture count distinguished.** If a parity on h marked coordinates is constant on the common domain punctured at all N coordinates, then Q=|W| and (1) implies

    h ≥ ceil((q+1+2√q−2N)/(2√q−1)).               (2)

For constancy on the native domain of exactly h poles, N=h, giving

    h ≥ ceil((q+1+2√q)/(2√q+1));
    q=s² (s even): h ≥ s/2+1.                     (3)

Thus for square q≥16 the actual global minimum native support is in [s/2+1,s−1]. We do not claim the upper bound is optimal over arbitrary pole locations. Formula (2), not (3), must be used when extra punctures have been removed. In the CFDA interior, (2) alone excludes any exact parity collapse for all sufficiently large d.

## 2. Exact residue-kernel enumeration in small square fields

For each finite pole set H, every residue coefficient is a d-bit unknown. At each x∈K\H impose the homogeneous linear equation Tr Σ c_t/(x−t)=0. Row/column elimination over F₂ is exact, using packed integer columns. Infinity contributes no further condition. If some coefficient vanishes, the point at its pole becomes newly unpunctured; evaluate the regular part independently there and require trace zero. For d=4,6,8,10,12 the complete kernel was exhaustively enumerated (all nonzero vectors, not sampled). Results:

| d | s | kernel dim | native-collapse vectors | min support | number with min support |
|---:|---:|---:|---:|---:|---:|
|4|4|5|31|3|4|
|6|8|8|255|7|24|
|8|16|11|2047|15|112|
|10|32|14|16383|31|480|
|12|64|17|131071|63|1984|

Every nonzero vector also collapses on its *native* good domain. The computed dimensions equal 3m−1, the dimension of the explicit theorem's family, so the theorem classifies the complete kernel in these five fields. At m=1 a separate direct subfield check gives the original two-pole collapse, not the weighted s−1 improvement. These data do not prove the all-field statement. The separate [subfield-classification.md](subfield-classification.md) supplies a proof of the full kernel classification for every quadratic binary subfield, using a Hermitian moment criterion and the classical direction theorem. The minimum over unrestricted other pole sets remains open. Fifty additional residue-kernel searches (including constant column, binary/partial-subfield pole sets, and varying d=2,…,12) are recorded with complete ranks and nullities in JSON. Full column rank excludes every residue choice for that particular pole set, not every pole set of that size.

## 3. A rigorous rational-interpolation obstruction

There is a difference between pointwise zero trace and an actual rational Artin–Schreier coboundary. Suppose f=A/D where D has h distinct finite roots, all residues nonzero, deg A<h, and no infinity pole. Let g=P/R be a rational function reduced and regular at every finite point of the native good domain, with degree m=max(degP,degR). If

    f(x)=g(x)²+g(x)+c

at every such point, then A R²+D(P²+PR+cR²) is a polynomial of degree at most h+2m vanishing at all q−h distinct good finite points. It is nonzero because identically equal rational functions would contradict the odd simple pole of f (a pole of g²+g has even order). Therefore

    m ≥ ceil(q/2−h).                              (4)

If an additional N−h finite points are removed, the argument instead gives m≥ceil((q−N−h)/2), provided g is regular at the retained points. Conversely, when the parity is identically zero, at each good point independently choose a root of Y²+Y=f(x) in K; ordinary Lagrange interpolation of the chosen values gives a polynomial g of degree at most q−h−1. The same construction works for parity one after adding a constant of trace one. Thus pointwise coboundaries exist exactly in the zero-trace sense but cannot generally be represented by low-degree rational functions. This does not exclude efficient Boolean algorithms or high-degree rational functions with small straight-line programs.

## 4. Sharper unconditional observation thresholds

For a bounded [0,1] function depending on t fixed, arbitrary parity queries, let their independent rank be r≤t. Push the source onto F₂^r. Every nontrivial pushforward character is a nontrivial original parity and has bias at most B=2(N−1)√q/Q (N≥2). Parseval and Cauchy–Schwarz give total variation distance at most (1/2)√(2^r−1)B. This controls *every* nonlinear postprocessing of those queries. For N≤2^{√d}, B≤4·2^{√d−d/2} for sufficiently large d. Hence the proposed error 2^{−d^{1/4}} holds whenever t≤floor(d−2√d−2d^{1/4}−2). This is an almost-d-bit nonadaptive threshold, not an adaptive-tree theorem. The earlier adaptive bound 2^t B gives the same proposed error through t≤floor(d/2−√d−d^{1/4}−2), rather than only d/4.

For real Fourier degree at most r, write B_r=max_{1≤h≤min(r,N)}[2(h−1)√q+N−h]/Q. For any [0,1]-valued observation H, its nonconstant Fourier ℓ² norm is sqrt(Var_U(H))≤1/2, so

    |E_μ H−E_U H| ≤ (B_r/2) sqrt(Σ_{j=1}^r binom(N,j)).    (5)

For large d in the proposed interior and 1≤r≤N, B_r≤4r/√q. The elementary bound Σ_{j=1}^r binom(N,j)≤(N+1)^r yields discrepancy ≤2r·2^{−d/2}(N+1)^{r/2}; thus r log₂(N+1)+2log₂(2r)≤d−2d^{1/4} suffices. For N≈2^{√d}, this reaches real Fourier degree (1−o(1))√d. Note carefully that a degree-three polynomial over F₂, viewed as a phase, generally has *large* real Fourier degree. The next section tests that separate nonlinear class numerically; (5) does not bound it automatically.

## 5. Actual d=12–16 calibrations

The attached standard-library Python module constructs each finite field via a primitive binary polynomial checked by enumerating its full multiplicative cycle. Field multiplication, absolute traces, all source word counts, Walsh transforms, pointwise parities, and Boolean polynomial evaluations use integers. Four actual families per d are tested: seeded generic poles with nonzero random residues and one pole at infinity; consecutive binary labels with unit residues; an additive binary subspace with unit residues; and a truncated/full Frobenius orbit with simultaneous Frobenius residues. N is floor(2^{√d}) except the additive subspace (largest power of two ≤N). For each configuration:

- every one of 2^N−1 nonempty signed Walsh sums is computed, and separately compared with (1);
- all coordinate, pair, and triple parities are checked against direct bitset evaluation;
- all F₂ polynomial evaluation columns through degree 3 are tested for full rank on the actual source support;
- 64 quadratic and 64 cubic phases (sparse and dense seeded selections, including disjoint blocks) are evaluated on the complete source and complete uniform cube; the largest acceptance discrepancy in each tested list is recorded exactly as a rational number;
- support size, collision counts and total variation are computed exactly.

Selected maximum absolute raw Walsh sums, largest observed nonlinear acceptance discrepancies (not maxima over all phases), and field sizes are:

| d | family | N | max abs W | quadratic | cubic |
|---:|---|---:|---:|---:|---:|
|12|generic|11|222|.019090|.022252|
|12|binary|11|250|.019617|.015726|
|12|subspace|8|249|.027566|.021941|
|12|Frobenius|11|276|.019862|.019156|
|13|generic|12|321|.013874|.013042|
|13|binary|12|323|.013374|.013495|
|13|subspace|8|305|.019433|.019054|
|13|Frobenius|12|317|.013671|.018487|
|14|generic|13|540|.011605|.010317|
|14|binary|13|528|.009479|.010826|
|14|subspace|8|409|.009848|.007447|
|14|Frobenius|13|414|.008551|.009528|
|15|generic|14|791|.008041|.006697|
|15|binary|14|833|.006642|.008674|
|15|subspace|8|535|.012598|.007962|
|15|Frobenius|14|611|.007680|.006449|
|16|generic|16|1193|.004785|.004831|
|16|binary|16|1113|.004525|.005954|
|16|subspace|16|1113|.005135|.006196|
|16|Frobenius|16|957|.009776|.004816|

All 20 Reed–Muller evaluation matrices through degree 3 have full column rank: no nonzero degree ≤3 Boolean polynomial vanishes identically on those actual finite source supports. This is strictly weaker than proving quantitative correlation cancellation against all quadratic/cubic phases. For d=16, the binary and additive-subspace families coincide, as their N is a power of two; they are not independent geometry samples. The full Frobenius orbit has a genuine cyclic symmetry (simultaneous squaring of seed, poles and residues rotates the output because the trace is invariant under squaring); this is equivariance, not a deterministic parity relation. In these fields the proposed N is not yet much larger than d, so the data do not calibrate the true asymptotic stretch regime. The tests are not evidence of computational hardness against all circuits.

`python finite_field_audit.py --output finite_field_audit.json` regenerates all exact data. The total is 520,444 checks/counts, consisting of exact Walsh-vs-bound tests, pair/triple independent comparisons, nonlinear selected evaluations, rank computations, original unweighted collapse point tests, and exhaustive native-domain kernel-vector checks. The nonlinear count refers to actual exact evaluations, not 128 theorems for arbitrary phases. Independent reproducibility is encouraged. Classical ingredients are the Hasse–Weil bound and ordinary Artin–Schreier point counting; the weighted construction and its application to this marked-source threshold are the specific new calculations here. No priority claim beyond this audit is made.
