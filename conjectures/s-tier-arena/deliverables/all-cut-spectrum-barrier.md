# All-Cut Schmidt Spectra Cannot Certify Circuit or Quantum State Complexity

Research note · 18 December 2026 · AI-assisted mathematical draft for independent review

**How much information about a computation survives if we know all of its bipartite spectra?** For every fixed $\delta<1/2$ we construct a family of sign tensors carrying an arbitrary truth table on $\Omega _ \delta(n)$ bits. Every member has the same singular values across every bipartition even after an arbitrary joint linear map on any $\lfloor\delta n\rfloor$ or fewer input factors. One member is a cubic Boolean phase. Other members require exponentially large circuits, even for approximate evaluation or preparation. We also determine the optimal subcode extraction rate in a random linear code near the Gilbert–Varshamov bound for $1/3\le\delta<1/2$.

The negative result concerns a universal inference of complexity from these data. A spectrum might still certify hardness on other families. The counting argument gives no explicit hard function.

## 1. The observation

For a binary support $S\subseteq\lbrace 0,1\rbrace ^n$ and arbitrary signs $\varepsilon_s$, write $v _ \varepsilon=\sum _ {s\in S}\varepsilon_s |s\rangle$. Choose positions $E$ and apply any complex linear map on those tensor factors jointly, with output a finite tensor product. The untouched factors may undergo individual unitaries. Then choose any bipartition of all output factors and record the full singular spectrum of the resulting flattening, without normalization. This includes the weight of a postselection. Every test starts from a fresh copy. A sequence of tests on a single copy acting on progressively different sets of positions falls outside this model.

Call $S$ admissible for $t$ deletions if all these observations for $|E|\le t$ are independent of the signs. For $|S|\ge2$, let $d _ {\rm obs}(S)$ be the least number of deletions at which a test can detect a difference. We suppress the vacuous singleton case.

**Forest criterion.** After deleting $E$, split the remaining coordinates into $A,B$. Draw a bipartite multigraph with one edge per original word $s$, joining $s_A$ to $s_B$. Even the empty string is a valid vertex. Two parallel edges form a cycle. A support is admissible precisely when every one of these graphs is a forest.

To see sufficiency, choose a root in each tree. Assign signs at the vertices by propagation so their product across each edge is its prescribed sign. The all-positive vector is transformed into $v _ \varepsilon$ by diagonal unitaries on $A$ and $B$. They commute with the joint operation on $E$, regardless of how the output of that operation is split. The remaining unitaries act separately on the two sides. The diagonal choices may depend on the cut.

For necessity, map every basis vector on $E$ to the scalar one. Flipping one of several parallel edges decreases the squared norm from its all-positive value. In a simple graph with a cycle of length $2h$, write $M$ for the resulting signed matrix. The trace of $(MM^{\ast})^h$ sums the products along closed walks of length $2h$. Starting with all signs positive, flip one edge of the cycle. A walk around the cycle changes sign and no term can increase. Thus some singular value changes.

**Exact formula.** Take a cyclic list of $2h$ distinct words $s_i$ with $s _ {2h+1}=s_1$. Let $U$ be the union of the coordinates changing on odd steps $s_i\to s _ {i+1}$ and $V$ the analogous union on even steps. Then

$$
d _ {\rm obs}(S)=\min _ {h\ge1,\ s_i\ {\rm distinct}}|U\cap V|. \tag{8}
$$

Consecutive edges in a cycle share alternate endpoints, so any position changing on steps of both parities must have been deleted. Conversely, delete the intersection, assign the two remaining types of changes to opposite sides, and assign unchanged positions arbitrarily. The listed edges form a closed trail. Repeated vertices cause no problem since the edge labels are distinct. Such a trail contains a cycle. The case $h=1$ gives ordinary pairwise Hamming distance as an upper bound.

Four-cycles alone do not suffice. On four bits take words with integer values $0,1,5,6,10,8$. No cut contains a four-cycle. The low two bits versus the high two bits give a six-cycle. Flipping the sign of word zero changes the first three Gram power traces from $(6,18,66)$ to $(6,18,54)$.

## 2. Why quadratic encoders outperform linear ones

For a binary linear code $C$,

$$
d _ {\rm obs}(C)=\min _ {u,v\in C\setminus\lbrace 0\rbrace }
|\mathrm{supp}u\cap\mathrm{supp}v|,\tag{9}
$$

allowing $u=v$. Indeed, if puncturing causes a collision there are parallel edges. Otherwise a cut with neither side injective supplies two nonzero words supported on opposite sides after puncturing. Together with their sum and zero they give a four-cycle. Conversely, deleting the intersection in (9) either causes a collision or leaves two nonzero words of disjoint support, giving such a cut. At zero deletions this is the familiar linear intersecting code condition, discussed by [Randriambololona, p. 2](https://arxiv.org/pdf/1010.5764#page=2).

For dimension $m$, two independent uniformly sampled nonzero codewords are simultaneously one in any given coordinate with probability at most $(2^{m-1}/(2^m-1))^2$. Hence $d _ {\rm obs}/n\le1/4+o(1)$ as $m\to\infty$. For any $\delta<1/4$ a positive rate is possible. Use a systematic encoder $(x,g(x))$ with $r=n-m$ independent uniform linear check functions. Two distinct nonzero messages have check-coordinate intersection distributed as $\mathrm{Bin}(r,1/4)$, and the repeated-message case gives $\mathrm{Bin}(r,1/2)$. A binomial tail bound and union over at most $2^{2m}$ pairs suffice for small positive $m/n$.

For any support of size $M$, the average distance over distinct pairs is at most $nM/(2(M-1))$ by counting unequal pairs per coordinate. Thus the largest possible asymptotic deletion fraction for growing supports is at most one half. **Quadratic checks approach this limit at positive rate for each fixed $\delta<1/2$.**

Choose the $r$ check functions independently and uniformly among all multilinear Boolean polynomials of degree at most two, including constants. Values at any five distinct inputs are independent and uniform. Indeed, fix one of them. Partition the others into two groups of at most two. The affine span of two distinct binary points consists only of those points, so for each group an affine function can vanish on it and equal one at the chosen point. For an empty group take one. The product interpolates the single-point indicator, proving surjectivity of the joint evaluation map.

For each ordered segment in the next table, a check position belongs to both change sets with the indicated probability $q_j$.

| Distinct words in order | $q_j$ | Count |
|---|---:|---|
| Two, traversed both ways | $1/2$ | Two unequal bits |
| Four in a cycle | $5/8$ | Of 16 patterns, four miss each parity of changes and two miss both |
| Five along four consecutive steps | $9/16$ | The four successive differences are independent fair bits |

Every longer cycle contains the last type of segment. Its forced deletions persist on the entire cycle. Write $D(a\Vert b)=a\log_2(a/b)+(1-a)\log_2((1-a)/(1-b))$ and $H(a)=-a\log_2 a-(1-a)\log_2(1-a)$ with continuous endpoint conventions. For $a<q$, the lower tail of $\mathrm{Bin}(r,q)$ at $ar$ is at most $2^{-rD(a\Vert q)}$, by applying Markov to $z^X$ with $z=a(1-q)/(q(1-a))$ and taking the limit at zero. For $t=\lfloor\delta n\rfloor$, it suffices that

$$
t/r<1/2,\qquad \sum _ {j=2,4,5}2^{jm-rD(t/r\Vert q_j)}<1. \tag{10}
$$

Each exponent is negative by a linear margin for sufficiently small fixed positive $m/n$. Therefore there is a systematic encoder with $d _ {\rm obs}>t$. Its description has polynomial size. This is a nonuniform existence proof.

## 3. An exponential range of complexities inside one observation class

Apply Hadamard gates individually to the $r$ check positions of the systematic code state with signs $(-1)^{f(x)}$. Its coefficient at $(x,y)$ becomes

$$
2^{-r/2}(-1)^{f(x)+g(x)\cdot y}.
$$

The local gates can be absorbed into the chosen map on $E$ or into side unitaries. Thus for every sufficiently large $n$ one fixed polynomial $P(x,y)=g(x)\cdot y$ of degree at most three over $\mathbb F_2$ gives the same observations on the sign tables of all $F_f(x,y)=f(x)\oplus P(x,y)$. Here $m=\Omega _ \delta(n)$ and $P(x,0)=0$. For $\delta<1/4$ degree two suffices.

**Boolean circuits.** The baseline $F_0$ has polynomial size. Restriction to $y=0$ recovers $f$. In fact a random $f$ is hard even for average approximation. For a proposed answer $B(x,y)$ put $a_x=\mathbb E_y(-1)^{P(x,y)+B(x,y)}$ under uniform $y$. To be correct on at least three quarters of all inputs one needs

$$
\sum_x a_x(-1)^{f(x)}\ge2^{m-1}.
$$

For independent uniform signs $\epsilon_i$, $\mathbb E e^{s\sum_i b_i\epsilon_i}\le e^{s^2\sum_i b_i^2/2}$ by $\cosh u\le e^{u^2/2}$. Taking $s$ optimal gives probability at most $\exp(-2^m/8)$ here. Circuits of size $s$ over a fixed finite bounded-fan-in basis have at most $\exp(O(s\log(n+s)))$ descriptions by specifying each gate and its inputs. For $s=c2^m/m$ and small enough $c$ the union bound works. Randomization cannot improve this average bound since the coins could be fixed.

**Pure states.** Normalize the encoded vector. The easy state is prepared by superposing $x$, reversibly evaluating $g$, uncomputing work bits and applying the check Hadamards. Allow Hadamard, CNOT and Toffoli or polynomial-size decompositions thereof. If a fixed output state $\rho$ is within trace distance $1/4$ of the target, the target projector has expectation at least $3/4$. The top eigenvalue is at least $3/4$ and the remaining eigenvalues sum to at most $1/4$. The top eigenvector therefore has squared overlap at least $1/2$ with the target. In the orthonormal transformed code basis, its coefficients have squared sum at most one. Applying the preceding sign bound to real and imaginary parts gives probability at most $4\exp(-2^m/8)$ of this event. A circuit with zeroed ancillas, arbitrary discarded work bits and $s$ bounded-arity gates needs only $O(n+s)$ wire labels. Counting gives the same lower bound. Even allowing arbitrary one- and two-qubit unitary gates, an operator-norm net of radius $1/(16s)$ has polynomially many points per gate by fixed-dimensional volume comparison. Telescoping bounds the final trace-distance change by $1/16$, including after discarding ancillas. Thus the exponential lower bound holds at precision $1/8$ in this model. Preparation is without postselection.

**Finite-field evaluation.** Over $\mathbb F_3$, Boolean XOR is implemented by $a+b-2ab$, and AND by multiplication. Thus the baseline sign table is easy to evaluate by an arithmetic circuit on Boolean inputs. The two outputs $1,-1$ are distinct in this field, so finite circuit counting gives the same exponential worst-case separation. The unnormalized two-by-two Hadamard matrix is invertible over $\mathbb F_3$. For every cut, the sparse sign choices differ by invertible diagonal scalings on the two sides. Thus all dense evaluation tables have identical ranks on each cut also over $\mathbb F_3$. A union bound allows the three hardness conclusions for the same $f$. There is no lower bound here for a named explicit family or for general propositional proof length.

## 4. How large can the support be?

For fixed $0\le\delta<1/2$ let $R _ {\rm obs}(\delta)$ be the limsup of $n^{-1}\log_2$ of the largest support with $d _ {\rm obs}>\lfloor\delta n\rfloor$. Let $R_2(\delta)$ denote the corresponding rate using ordinary minimum Hamming distance. Put $G(\delta)=1-H(\delta)=D(\delta\Vert1/2)$. Always $R _ {\rm obs}\le R_2$ by (8), and $R_2\ge G$ by greedily deleting Hamming balls of radius $\lfloor\delta n\rfloor$ after each choice. Each ball contains at most $2^{nH(\delta)}$ words by the binomial bound.

**Low deletion fractions.** Delete $t=\lfloor\delta n\rfloor$ positions and split the remaining positions evenly. A forest has fewer edges than vertices, so

$$
|S|\le2^{\lfloor(n-t)/2\rfloor}+2^{\lceil(n-t)/2\rceil}-1,\qquad
R _ {\rm obs}(\delta)\le (1-\delta)/2.
$$

Thus $R _ {\rm obs}<G\le R_2$ for $0\le\delta<\delta_0$, where $H(\delta_0)=(1+\delta_0)/2$ and $\delta_0\approx0.13340477$. The root is unique on $(0,1/2)$ by strict concavity and the endpoint signs.

**A deletion lower bound.** Sample $\lfloor2^{Rn}\rfloor$ independent uniform binary words, keeping their indices distinct even if values repeat. Check all ordered configurations on distinct indices of the following four types.

| Type | Size $j$ | Probability $q$ of forced deletion in one coordinate |
|---|---:|---:|
| Pair | 2 | $1/2$ |
| Four-cycle | 4 | $5/8$ |
| Six-cycle | 6 | $25/32$ |
| Seven-word path | 7 | $49/64$ |

For a cycle of length $2h$, the forbidden patterns change on both parities of steps. There are $2^{2h}-2^{h+1}+2$ such patterns by inclusion-exclusion. For the seven-word path the six successive differences are independent fair bits and the probability is $(1-2^{-3})^2$. Every cycle of length at least eight contains this path. If a segment already forces more than $t$ deletions, so does the full cycle. The expected number of bad configurations divided by the number of samples is at most a sum of terms $2^{n((j-1)R-D(\delta\Vert q))}$. Remove one index per bad configuration. This proves

$$
R _ {\rm obs}(\delta)\ge\min _ {(j,q)\text{ in table}}\frac{D(\delta\Vert q)}{j-1}. \tag{11}
$$

At $\delta=0$ this gives $(1/6)\log_2(64/15)$. This argument makes no efficiency assertion for the encoder.

**High deletion fractions.** For each of the last three pairs the function $D(\delta\Vert q)-(j-1)G(\delta)$ is concave since the two divergences have the same positive second derivative. It is strictly positive at $1/2$. At $1/3$ strict positivity reduces to the rational comparison

$$
\frac4{27q(1-q)^2}>\left(\frac{32}{27}\right)^{j-1}.
$$

Substitution verifies all three comparisons. Hence

$$
G(\delta)\le R _ {\rm obs}(\delta)\le R_2(\delta)
\qquad (1/3\le\delta<1/2). \tag{12}
$$

One may improve $1/3$ here to the unique zero in $(0,1/2)$ of $D(\delta\Vert5/8)-3G(\delta)$, approximately $0.32871344$. Indeed the other two comparisons already hold at $5/16$ by substitution, and this zero lies above $5/16$. We keep the rational endpoint in (12) because it also controls the subcode result below.

**A conditional prediction.** In the [distance and decoherence conjecture](DELIV-04.md), the quantity at dephasing probability zero is the maximum of $(S(\mathrm{diag}\rho)-S(\rho))/n$ over density matrices whose entries vanish at distinct pairs of strings at distance below $\lceil n\delta\rceil$. The entropy is in bits. A uniform superposition of any code of minimum distance $>\delta n$ is feasible and gives the normalized logarithmic code size. The conjectured limit $G(\delta)$ therefore gives $R_2(\delta)\le G(\delta)$. This would force equality throughout (12). Under that hypothesis $R _ {\rm obs}$ cannot be real analytic throughout $(0,1/2)$, by uniqueness of analytic continuation from the high-deletion interval and the strict low-deletion gap. We have not located a unique transition point. The equality with $R_2$ at high deletion fractions is conditional.

## 5. How much can be kept from a linear code?

The loss in extracting a subcode can be pinned down even without assuming the preceding conjecture.

**Theorem.** Fix $1/3\le\delta<1/2$. Let $k/n\to R$ for $0<R<G(\delta)$ and let $C$ be the image of a uniformly random binary linear map from $k$ bits to $n$ bits. With probability tending to one, $C$ has dimension $k$, minimum distance $>\delta n$, and

$$
(1-o(1))\thinspace 2^{\lfloor k/2\rfloor}
\ \le\ \max _ {S\subseteq C,\ d _ {\rm obs}(S)>\delta n}|S|
\ \le\ \sqrt{2|C|}+1 .
\tag{13}
$$

The conclusion persists for $k=\lfloor nG(\delta)-\sqrt n\rfloor$. In particular the limiting rate inside this ensemble at the Gilbert–Varshamov boundary is exactly $G(\delta)/2$.

**Deterministic upper bound.** Any affine plane $a+\lbrace 0,u,v,u+v\rbrace$ has three nonzero directions. The three pairwise support intersections of these directions are disjoint, since each active coordinate has exactly two ones among the directions. Some intersection has size at most $\lfloor n/3\rfloor$. Alternating steps in its two directions in (8) contradict admissibility. Thus distinct unordered pairs from $S$ have distinct binary sums. Since these sums lie in $C\setminus\lbrace 0\rbrace$, we get $\binom{|S|}2\le |C|-1$. This also explains why the strict inequality in the deletion threshold is relevant at $1/3$.

**A matching subcode.** A union bound over nonzero messages gives probability at most $2^{k-nG(\delta)}$ of any nonzero message mapping to weight $\le\delta n$. On its complement all pairs are safe. Let $b=\lfloor k/2\rfloor$ and embed $\mathbb F _ {2^b}^2$ linearly in the message space. In that subspace take

$$
T=\lbrace (x,x^3):x\in\mathbb F _ {2^b}\rbrace ,\qquad M=|T|=2^b.
$$

For two distinct arguments their sum $s$ is nonzero, and $x^3+(x+s)^3=s^3+s\thinspace x(x+s)$. Knowing the sum of the two graph points determines the sum and product of the arguments and hence their unordered pair. Thus $T$ has no nontrivial four-point binary relation.

For a fixed list of distinct graph points, the successive bit differences in one random output coordinate are uniformly distributed on the image of the linear evaluation map on their successive message differences. All constraints on these differences come from **even** zero-sum subsets of the list. To see this, the incidence vectors of the steps of a path span the even-parity subspace of the vertex labels, and the same holds for a cycle. The XOR of the corresponding message points must vanish for a relation to hold. Equivalently, one can add an independent random common bit to every output bit without changing any difference. This makes the bit patterns uniform subject precisely to the even relations.

For up to seven distinct points, an even relation can only have size six. There is at most one such relation since the symmetric difference of two distinct six-subsets of seven points has size two. This gives the following bounds, uniform over the ordered lists. Here $a$ denotes the exponent in a bound $O(M^a)$ for their number.

| Type | $a$ | Lower bound $q$ for probability a position must be deleted |
|---|---:|---:|
| Four-cycle | 4 | $5/8$ |
| Six-cycle with no even relation | 6 | $25/32$ |
| Seven-word path with no even relation | 7 | $49/64$ |
| Six-cycle with a relation | 4 | $9/16$ |
| Seven-word path with a relation | 5 | $21/32$ |

For the last two counts choose the locations of the six participating words and four of their values. The remaining pair is determined up to order by its sum. A possible seventh point has $M$ choices. For the six-cycle the even-parity condition leaves 32 patterns. Missing all odd changes allows eight, and missing all even changes allows eight, with two in common. For the seven-word path the condition is even parity off one omitted point. If an endpoint is omitted, one type of missed change allows 16 patterns and the other eight. If an interior point is omitted, each allows eight. The intersection always has size two. The forced counts are therefore 42 or 50 out of 64. The coordinates are independent across the random map.

For each row of this table,

$$
D(\delta\Vert q)>(a-1)G(\delta)/2,\qquad 1/3\le\delta\le1/2.
$$

Concavity and the endpoint check work as before, now with $[4/(27q(1-q)^2)]^2>(32/27)^{a-1}$. Thus the expected number of bad segments is $o(M)$ by a fixed exponential margin. With high probability remove $o(M)$ words, one for each surviving bad segment. The pair bound handles all pairs simultaneously. Longer cycles contain a tested path, so the remainder is admissible. This proves (13). Although $T$ has no four-point relations, assuming independence on its six-point configurations would have given an incorrect probability. No uniform assertion about all high-distance nonlinear codes follows.

## 6. Exactly which information is missing?

For the sparse tensor, restricting to any specified row and column sets after a fixed cut preserves the diagonal sign equivalence. For the dense table and the cut $x\mid y$, changing $f$ just flips rows. From the viewpoint of XOR communication the sender can perform the flip locally. All input distributions and budgets therefore give the same optimum for this cut, even when local computation is expensive.

In contrast, for a dense sign table the singular values of **labeled two-by-two submatrices across all cuts** recover its Boolean exponent up to an affine function. Fix every bit except two and put these on opposite sides. The determinant modulus, obtained as the product of the singular values, is zero or two according to the mixed binary second difference. Equal data imply that every first difference of the XOR of two exponents is constant, so that XOR is affine. Supplying its value at zero and the unit vectors removes the ambiguity. This distinction matters for [the local square-root question](10-local-square-root.md), which quantifies over submatrices of a fixed character table. Our result does not exclude lower bounds using further structure or labeled local data. Neither does it assert that just the maximum local norm determines the table.

## Reproduction and limits

Run `python3 -B phase_11.py` and `python3 -B sidon_12.py` with the standard library. The [first script](phase_11.py) and [record](phase_11.txt) examine all binary supports of at least two words through four coordinates, check (8) independently up to six words there, and compare all 256 sign assignments across 63 nontrivial cuts in a seven-bit example via exact Gram power traces. It also checks the rational endpoints of (12). The [second script](sidon_12.py) and [record](sidon_12.txt) check the cubic graph for $2\le b\le8$, enumerate the dependent patterns and verify the five rational endpoint inequalities for (13). These checks do not imply any asymptotic statement on their own. The rate comparisons leave an intermediate interval unresolved. No priority or external peer-review claim is made.
