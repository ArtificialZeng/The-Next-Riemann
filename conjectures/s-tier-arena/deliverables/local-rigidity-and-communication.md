# Local Approximate Matrix Rigidity, Quantum-Classical Communication Tradeoffs, and Single-Pullback Obstructions under the Local Square-Root Law

Research note · 18 December 2026 · AI-assisted derivations and finite checks. The strengthened arguments below await independent review.

**Abstract.** Fix a prime field. How much can be predicted about the multiplicative character of a difference when the input sets can be chosen adversarially? We give finite upper and lower bounds for every communication budget. The exact asymptotic exponents for all lists are equivalent to the local square-root conjecture for differences. One classical bit buys a factor at most $\sqrt2$ in the spectral bound even with prior entanglement, and one qubit buys a factor at most two. We also derive local error-tolerant rigidity and give an unconditional obstruction to reducing all kernels to a single difference table. For a kernel built from an order-three projective map, even unrestricted reindexing, unbounded complex row and column weights and a fixed-rank summand leave a positive density of errors of fixed size.

## 1. The local question

Use complex rank, operator norm, Frobenius norm and nuclear norm, denoted by $\mathrm{rank},\Vert \cdot\Vert ,\Vert \cdot\Vert _ F,\Vert \cdot\Vert _ {\ast}$. Write

$$
\Lambda(H)=\max _ {A,B\ne\varnothing}
\frac{\Vert H _ {A,B}\Vert }{\sqrt{\max(|A|,|B|)}}.
$$

For a fixed first-order ring formula defining a total function $f:\mathbb F_p^2\to\mathbb F_p$ with parameters, set $K _ {xy}=\chi(f(x,y))$. All multiplicative characters, including the principal one, vanish at zero by convention. The [local square-root conjecture](10-local-square-root.md) asks for an integer $r$ depending only on the formula such that

$$
\inf _ {\mathrm{rank}D\le r}\Lambda(K-D)\le p^{o(1)}. \tag{L}
$$

One $D$ must work on all blocks. The bound means $C _ {\Phi,\epsilon}p^\epsilon$ for every $\epsilon>0$, uniformly in all admissible parameters and characters, with $r$ independent of $\epsilon$. Throughout we use odd primes.

For a nonprincipal character let $P^\chi _ {xy}=\chi(x-y)$ and $M^\chi=P^\chi+I$. Write

$$
T_p=\max _ {\chi\ne 1}\Lambda(M^\chi).
$$

**The difference case of (L) is equivalent to $T_p=p^{o(1)}$.** First, $P^\chi(P^\chi)^{\ast}=pI-J$ with $J$ the all-ones matrix. For distinct rows the ratio $(x-y)/(x'-y)$ runs once over the field except 1 when $y\ne x'$. This gives the off-diagonal sum $-1$. If $\Lambda(P^\chi-D)\le T$ and $\mathrm{rank}D\le r$, then $\Vert D\Vert _ {\ast}\le r(1+T)\sqrt p$. Average the identity $P^\chi=(P^\chi-D)+D$ over simultaneous translations of both indices. The first average has local norm at most $T$. Each entry of the second has modulus at most $\Vert D\Vert _ {\ast}/p$ by singular value decomposition and Cauchy–Schwarz on the translates. Its local norm is at most $r(1+T)$. Finally $\Lambda(I)=1$. The reverse implication uses $D=0$. All arguments also apply to the quadratic character $\eta$ alone if the maximum is restricted to it.

## 2. What local rigidity adds

### An unconditional baseline

Let $R_H(r)$ count the fewest arbitrary changes needed to reach rank at most $r$. For $1\le 2r\le p$,

$$
R _ {P^\chi}(r)\ge p(p-2)/(4r).
$$

Adapt the row selection argument in [de Wolf, Theorem 2](https://homepages.cwi.nl/~rdewolf/publ/qc/qrigid.pdf#page=4). Among $2r$ rows one can arrange at most $2rs/p$ changes if there are $s$ in total. Delete columns containing such a change. The remaining block has rank at most $r$, squared norm at most $p$, and squared Frobenius norm at least $2r(p-1-2rs/p)$. Comparing with $rp$ gives the result.

### Two pullbacks

In a quadratic difference table, $\eta(x^3+xy+y)$ is row $-x^3/(x+1)$ multiplied by $\eta(-(x+1))$ for $x\ne-1$. The remaining row is constant $\eta(-1)$. Each ordinary row index occurs at most three times. Thus the rigidity at rank $r+1$ is at most $3 R _ {P^\eta}(r)$ and the squared local norm is at most $3\Lambda(P^\eta)^2+1$. Partition the ordinary rows into at most three injective classes and add the squared output lengths.

Likewise $\eta(y^2-x^3-ax-b)=\eta(-1)P^\eta _ {x^3+ax+b,y^2}$ has row multiplicity at most three and column multiplicity at most two. Its rigidity at rank $r$ is at most $6R _ {P^\eta}(r)$ and its local norm at most $\sqrt6\Lambda(P^\eta)$ by the two repetition operators. No nonsingularity assumption on the cubic is needed. The quasi-polynomial non-rigidity result for abelian circulants in [Dvir and Liu, Definition 1.3 and Theorem 1.4](https://arxiv.org/pdf/1902.07334#page=4) therefore transfers over $\mathbb C$ to both examples, absorbing fixed factors by reducing the error exponent. These examples give no Valiant circuit lower bound.

### A local estimate with unrestricted outliers

Set $Q=K-D$ with $\mathrm{rank}D\le k$ and $\Lambda(Q)\le T$. In an $a\times b$ block, $a\le b$, assume $|Q _ {ij}|\le B$ and $\Vert Q _ {A,B'}\Vert _ F^2\ge\delta ab$, writing $A,B'$ for its index sets. Suppose a rank $r$ fit to $K$ has total squared error at most $\epsilon ab$ off any $s$ exceptional entries. The fit can be arbitrarily large there. For every integer $1\le l\le a$,

$$
s\ \ge\ \frac{ab}{B^2l}\left(\delta-\epsilon-\frac{(r+k)T^2}{l}\right). \tag{4}
$$

Indeed choose $l$ rows uniformly without replacement. Remove all columns meeting an exceptional entry in these rows. At most $ls/a$ columns are removed in expectation. Expected remaining squared mass is at least $\delta lb-B^2l^2s/a$ and expected squared error is at most $\epsilon lb$. Subtract $D$ from the fit. Its rank is now at most $r+k$. Orthogonal projection onto its column space captures at most $(r+k)T^2 b$ squared mass since restriction cannot increase the norm of the original block. Rearrangement proves (4).

For $P^\chi$ take $D=0,B=1,\delta=1-1/b,T=\Lambda(P^\chi)$. Under the difference case of (L), any block with $a\ge p^\gamma$, $1\le r\le ap^{-\theta}$, fixed $\gamma,\theta>0$, and $\epsilon\le1/4$ satisfies $s\ge (ab/r)p^{-o(1)}$ by taking $l=\lceil4rT^2\rceil$. With $\sigma_j$ the block singular values we also have

$$
\mathrm{srank}\ge a(1-1/b)/T^2,\qquad
\sum _ {j>r}\sigma_j^2\ge a(b-1)-rT^2b.
$$

At least $a(1/2-1/b)/T^2$ singular values have square at least $b/2$. Bound those above the threshold by $T^2 b$ in squared size and the rest by $b/2$.

The mass condition in (4) concerns the residual. For $f=xy$ a rank-one correction can absorb the entire table. For a nonzero polynomial of fixed degree $d$, remove at most $d$ identically zero rows and columns on each side, by looking at one nonzero coefficient polynomial. Every remaining row has at most $d$ zeros. If also $\Vert K\Vert \le C\sqrt p$, then $\Vert D\Vert _ F\le\sqrt{kp}(C+T)$, so under (L) every such block with $ab\ge p^{1+\gamma}$ has residual Frobenius norm at least $(1-o(1))\sqrt{ab}$. For smaller blocks a separate argument is needed.

## 3. A communication experiment equivalent to the difference case

In each of $k$ independent coordinates Alice and Bob receive independent uniform elements of public nonempty lists $A_i,B_i\subseteq\mathbb F_p$. The characters $\chi_i$ are public and nonprincipal. Let

$$
W=\bigotimes_i M^{\chi_i} _ {A_i,B_i},\quad
u=\prod_i|A_i|,\quad v=\prod_i|B_i|,\quad
m=\prod_i m_i,\quad m_i=\min(|A_i|,|B_i|),\qquad
\rho=\Vert W\Vert /\sqrt{uv}\le T_p^k/\sqrt m.
$$

Each party outputs a sign. The score is $|\mathbb E[abW _ {xy}]|$. For quadratic characters it is the XOR bias after choosing the better global sign. For higher orders it measures a projection of the complex phase. It does not give the probability of guessing the entire phase.

Write $B_c,B^{\ast} _ c,Q_c$ for the supremum with $c$ classical bits, $c$ classical bits plus prior entanglement, and $c$ qubits plus prior entanglement respectively. We allow interaction, finite-dimensional shared states of arbitrarily large dimension, and shared randomness. Cost is worst-case, with a binary protocol tree for classical messages and a prescribed transmission schedule for qubits. Timing and silence carry no extra information.

**Finite bounds.** With an absolute $a_0>0$ we have

$$
B_c\le B_c^{\ast}\le \min(1,2^{c/2}\rho),\qquad
 Q_c\le\min(1,2^c\rho), \tag{1}
$$

$$
B_c\ge a_0\min(1,2^{c/2}/\sqrt m),\qquad
 Q_c\ge a_0\min(1,2^c/\sqrt m). \tag{2}
$$

These inequalities hold for arbitrary tensor products of unit-modulus matrices with the indicated dimensions. The bound on $\rho$ in terms of $T_p$ is where character sums enter.

### Proof of the upper bounds

Let $\gamma_2(Z)$ be the infimum of the product of maximum vector lengths in a factorization $Z _ {xy}=\langle u_x,v_y\rangle$. Then $\Vert Z\Vert _ {\ast}\le\sqrt{uv}\gamma_2(Z)$ by bounding the nuclear norm by the product of Frobenius norms of the factors. For $Z _ {xy}=\mathbb E[ab\mid x,y]$, trace duality bounds the score by $\rho\gamma_2(Z)$. For context, the standard acceptance-matrix bound appears in [Sherstov, Theorem 2.6](https://web.cs.ucla.edu/~sherstov/pdf/qsdpt.pdf#page=14). The following direct argument keeps the two sign outputs separate.

Purify the initial state to $\psi$ and pad paths to depth $c$. Fix shared randomness. For each transcript prefix $\tau$ and local input $x$, compose Alice's local operations conditioned on the received bits and selecting the specified sent bits. This trace-nonincreasing map has effect $E _ {x,\tau}$ on the initial Alice space, obtained by applying its adjoint to the identity. Unsent local outcomes can be retained in local memory. The initial effect is $I$. At an Alice transmission her two child effects sum to the parent. At a Bob transmission her effect is copied to both children since receiving a bit requires no postselection on her side. Any local processing on receipt can be deferred until her next operation. Write $F _ {y,\tau}$ for the corresponding Bob effects.

Assign a leaf of depth $c$ with $a _ \tau$ Alice bits and $b _ \tau$ Bob bits weight $w _ \tau=2^{(a _ \tau-b _ \tau)/2}$. Each generation multiplies the weighted effect sum by $\sqrt2$ on each side, using reciprocal weights for Bob. Thus

$$
\sum _ \tau w _ \tau E _ {x,\tau}=2^{c/2}I,\qquad
\sum _ \tau w _ \tau^{-1}F _ {y,\tau}=2^{c/2}I.
$$

At each leaf split the local effects according to the two possible outputs. Let $A=E^+-E^-$ and $B=F^+-F^-$. Since $-E\le A\le E\le I$, on its support $A=E^{1/2}CE^{1/2}$ for a self-adjoint contraction $C$, giving $A^2\le E$. The same holds for Bob. The unnormalized contribution of this path to $Z _ {xy}$ is $\langle\psi,A _ {x,\tau}\otimes B _ {y,\tau}\psi\rangle$ since the selected local operations on the path act on separate systems. Stack the vectors

$$
\bigoplus _ \tau\sqrt{w _ \tau}(A _ {x,\tau}\otimes I)\psi,\qquad
\bigoplus _ \tau w _ \tau^{-1/2}(I\otimes B _ {y,\tau})\psi .
$$

Each has norm at most $2^{c/4}$. This proves $\gamma_2(Z)\le2^{c/2}$ for classical transmission with entanglement. Averaging over shared randomness preserves the score bound. Replacing each qubit by [teleportation with two classical bits](https://people.umass.edu/~bvs/teleportation_paper.pdf) proves the quantum bound. We need no converse simulation of a one-bit alternating protocol.

### Proof of the lower bounds

First suppose Alice holds all shorter lists. Use $d=2$ for a bit and $d=4$ for a qubit by [superdense coding](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.69.2881). Divide her $m$ strings as evenly as possible into $L=\min(d^c,m)$ buckets. Send the bucket and output a predetermined row sign. To choose signs, take independent uniform signs $\varepsilon_x$. For one bucket $I$ and one column $y$, put $Z=\sum _ {x\in I}\varepsilon_xW _ {xy}$. Pairing indices gives $\mathbb E|Z|^2=|I|$ and $\mathbb E|Z|^4\le3|I|^2$. Interpolating gives $\mathbb E|Z|\ge\sqrt{|I|/3}$. For uniform $\theta$, the average of $|\Re(e^{i\theta}Z)|$ is $2|Z|/\pi$. Bob uses the sign of this real part. By averaging there are fixed row signs and a **single** phase giving at least

$$
\frac{2}{\pi\sqrt3\thinspace m}\sum_I\sqrt{|I|}\ \ge\ \frac{2}{\pi\sqrt6}\sqrt{L/m}.
$$

The last step uses $|I|\le2m/L$.

If the shorter side varies, group coordinates according to which party has the shorter list. Denote the two products of shorter lengths by $m' _ 1,m' _ 2$ and take $c_1=\min(c,\lceil\log_d m' _ 1\rceil)$ and $c_2=c-c_1$. Multiply the two local answers on each side. Independence multiplies the complex correlations, hence also their moduli. Since

$$
\prod _ {j=1}^2\min(1,d^{c_j}/m' _ j)\ge d^{-1}\min(1,d^c/m),
$$

(2) follows with $a_0=(2/(\pi\sqrt6))^2/2$. An empty group has score one. For a sign target, sending both shorter strings in their respective directions gives perfect score with at most $\lceil\log_d m\rceil+1$ units.

### Exact exponents and a two-copy converse

Suppose $(\log_p m)/k\to\alpha$ with $0<\alpha\le1$. Individual list sizes may vary arbitrarily and $k$ may grow. For $c/(k\log_2 p)\to\beta\ge0$, the difference case of (L) gives

$$
\frac{\log_p B_c}{k},\ \frac{\log_p B_c^{\ast}}{k}\ \longrightarrow\
-\tfrac12(\alpha-\beta) _ +,\qquad
\frac{\log_p Q_c}{k}\ \longrightarrow\ -(\alpha/2-\beta) _ + . \tag{3}
$$

This follows by taking logs of (1) and (2). For the quadratic XOR, keeping a fixed positive bias requires $(\alpha-o(1))k\log_2p$ classical bits even with entanglement, or $(\alpha/2-o(1))k\log_2p$ qubits with entanglement. The perfect-score protocols attain the leading constants. The event of correctly outputting every coordinate is a different problem.

**Converse at one interior point.** Each one of the three upper curves in (3) implies the difference case of (L). It suffices to test the following restricted family. Choose a single rectangular block $V$ with shorter length $n$, use $V\otimes V$, and take $c=\lceil\log_d n\rceil$ with the appropriate $d$. Require only a uniform upper bound $p^{o(1)}/\sqrt n$ at this budget. A protocol can send the entire shorter input of the first copy. Its score there is at least $2/\pi$ by choosing a common phase and taking signs of real parts. In the second copy both parties can output $+1$. Consequently every rectangular sum satisfies

$$
\left|\sum _ {i\in A,j\in B}M^\chi _ {ij}\right|
\le C_p\sqrt{|A||B|\max(|A|,|B|)},\qquad C_p=p^{o(1)}.
$$

If only the sequential form (3) is assumed, a violation by a fixed power of $p$ forces $n\ge p^{\epsilon}$ along a subsequence by the trivial score bound. Extract a further subsequence with $\log_p n\to\alpha>0$. At $k=2$ the relevant $\beta$ is $\alpha/2$ or $\alpha/4$, giving a contradiction to (3).

To recover the operator norm, take two unit vectors supported on a fixed block of maximum side $b$. For a nonnegative vector $z$ in decreasing order, the level-set representation has cost

$$
\int_0^\infty \sqrt{|\lbrace z>t\rbrace |}\thinspace dt
=\sum _ {j\ge1} z_j(\sqrt j-\sqrt{j-1})\le\Vert z\Vert _ 2\sqrt{1+\log b}.
$$

Split each complex vector into the four nonnegative parts of its real and imaginary components. Apply the rectangle estimate under both integrals, bounding the maximum side by $b$. This gives $\Vert V\Vert \le16 C_p(1+\log p)\sqrt b$. This proves the converse, including the two-copy test. In particular, a reverse implication does not require access to the zero-communication endpoint.

## 4. An unconditional obstruction robust to numerical errors

Let $\tau(x)=1/(1-x)$ on the projective line. Remove $0,1,\infty$ and the at most two fixed points. For the remaining rows let

$$
K _ {xy}=\eta((y-x)(y-\tau(x))), \tag{5}
$$

and set exceptional rows to zero. This is a fixed ring-formula kernel. Multiplication by the row sign $\eta(1-x)$ gives the polynomial version $\eta((y-x)((1-x)y-1))$ off the exceptional rows.

**Theorem.** For each fixed $r$ there exist $\delta_r>0$ and $p_r$ such that for $p>p_r$ every matrix

$$
U _ {xy}=D _ {xy}+\alpha_x\beta_y\chi(\phi(x)-\psi(y)),\qquad \mathrm{rank} _ {\mathbb C}D\le r, \tag{6}
$$

satisfies

$$
\lvert\lbrace (x,y):|K _ {xy}-U _ {xy}|\ge\delta_r\rbrace\rvert \ \ge\ \delta_r p^2.
$$

Both maps $\phi,\psi:\mathbb F_p\to\mathbb F_p$ are arbitrary. The weights are arbitrary complex numbers. The character may vary with $p$. The polynomial version has the same conclusion, possibly with a smaller constant. Only a bounded number of rows changes after undoing row signs.

The proof uses the classical [Weil character sum estimate, stated in §5.1.1 here](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35). In the form needed below, a polynomial of degree $d$ that is not a constant times a square over the algebraic closure has quadratic character sum of modulus at most $(d-1)\sqrt p$. Removing finitely many evaluation points adds at most their number.

### Step 1. Near orthogonality controls all fibers

The map $\tau$ has order three. The unordered pairs $\lbrace x,\tau(x)\rbrace$ of distinct ordinary rows differ. Thus their inner products are $O(\sqrt p)$ by the degree-four estimate, even if one root is shared. Each row has squared length $p-2$. In an ordinary column $y$ the two roots as a function of $x$ are $y,\tau^{-1}(y)$. Indeed the entries are the quadratic character of $(x-y)(x-\tau^{-1}(y))$ times a column sign and the common row factor $\eta(1-x)$ on ordinary indices. The same argument applies to columns after omitting $O(1)$ exceptional columns. Consequently $\Vert K\Vert =O(p^{3/4})$ by the maximum absolute row sum of the row Gram matrix, and only $O(p)$ entries vanish.

Suppose the conclusion fails. Along a sequence of primes the absolute errors are uniformly $o(1)$ except at $o(p^2)$ positions. Delete $o(p)$ rows and columns so each remaining line has $o(p)$ exceptions, and discard exceptional projective indices. All little-oh estimates for individual lines here are uniform, by thresholding at the square root of the bad density.

If $r+2$ surviving rows have equal $\phi$, restrict them to the common good columns. This loses only $o(p)$ columns. Their target Gram matrix is $pI+o(p)$ in operator norm because its dimension is fixed. Their approximating rows lie in a space of dimension at most $r+1$ by (6). A unit linear dependence among the approximating rows would give a target combination of length $o(\sqrt p)$, whereas the Gram lower bound forces length $(1-o(1))\sqrt p$. Contradiction. Likewise $\psi$ has multiplicity at most $r+1$ on surviving columns. All subsequent work takes place on this rectangle of side lengths $p-o(p)$.

### Step 2. A trimming lemma for low rank

On any rectangle of both sides $\gg p$, suppose $R$ has rank at most $r$ and modulus bounded by $B$ except at $o(p^2)$ entries. Delete $o(p)$ rows so each remaining row has $o(p)$ exceptions. If the new rank is $d>0$, take a largest-modulus $d$-minor. By Cramer's rule every row is a combination of these $d$ rows with coefficients of modulus at most one, since replacing a pivot row cannot increase the determinant modulus. Delete the $o(p)$ columns exceptional in any pivot row. Then every remaining entry is bounded by $rB$. Rank zero is immediate.

In particular if a uniformly bounded matrix $H$ of norm $o(p)$ agrees with $R$ up to uniform $o(1)$ errors off $o(p^2)$ entries, then $\Vert H\Vert _ F=o(p)$. On the trimmed rectangle $\Vert R-H\Vert _ F=o(p)$, hence $\Vert R\Vert =o(p)$ and $\Vert R\Vert _ F\le\sqrt r\Vert R\Vert =o(p)$. The lost part of $H$ costs $o(p^2)$ in squared mass.

### Step 3. Removing unbounded weights and the character order

Write $H _ \xi(x,y)=\xi(\phi(x)-\psi(y))$. For every nonprincipal $\xi$, $\Vert H _ \xi\Vert \le(r+1)\sqrt p$ by Step 1 and the two repetition operators. For the principal character $H _ \xi$ is all ones except at $O_r(p)$ entries. In this case absorb $\alpha\beta^\top$ into $D$ on the good positions and apply Step 2 to $K$, contradicting its squared mass. Hence $\chi$ is nonprincipal.

Fix $0<q<1/4$. On each side sort the weight moduli from largest to smallest. The product of the two $\lceil qp\rceil$-th largest moduli stays bounded. Otherwise pass to a subsequence where it tends to infinity. On the rectangle of those largest rows and columns divide (6) by $\alpha_x\beta_y$. The matrix $H _ \chi$ would agree to $o(1)$ off $o(p^2)$ positions with a rank $r$ matrix, impossible by Step 2 since only $O_r(p)$ entries vanish. The product of the two $\lceil qp\rceil$-th smallest moduli stays bounded away from zero, since a subsequence tending to zero on the small-weight rectangle would similarly contradict Step 2 for $K$.

Discard both tails on each side. On the resulting rectangle the products are bounded above and away from zero by constants depending on $q$. The matrix $H=K-\mathrm{diag}(\alpha)H _ \chi\mathrm{diag}(\beta)$ is bounded there, has norm $o_q(p)$, and approximates $D$ on good entries. Step 2 gives $\Vert H\Vert _ F=o_q(p)$. Squaring entries algebraically, using boundedness and the few zeros of $K$, gives

$$
\Vert \mathrm{diag}(\alpha^2)H _ {\chi^2}\mathrm{diag}(\beta^2)-J\Vert _ F=o_q(p).
$$

If $\chi^2$ were nonprincipal the first matrix would have norm $O_q(\sqrt p)$ while $J$ has norm $\gg p$. Hence $\chi=\eta$.

### Step 4. Rounding and the orbit contradiction

On all but $o_q(p^2)$ entries of the middle rectangle, $\alpha_x\beta_y$ is uniformly $o_q(1)$ from the sign $K _ {xy}H _ \eta(x,y)$, by the Frobenius estimate and thresholding. Pick a row with $o_q(p)$ bad columns and a good entry on it whose column has $o_q(p)$ bad rows. Delete those bad lines. For every remaining pair, including former bad entries, use

$$
\alpha_x\beta_y=\frac{(\alpha_x\beta _ {y_0})(\alpha _ {x_0}\beta_y)}{\alpha _ {x_0}\beta _ {y_0}}.
$$

Rounding the three factors gives signs $s_x,t_y$ with $\alpha_x\beta_y=s_xt_y+o_q(1)$ uniformly. Let $q$ tend to zero sufficiently slowly by a diagonal choice. On a rectangle missing $o(p)$ lines on each side the products are uniformly close to these signs and

$$
K _ {xy}=s_xt_y H _ \eta(x,y) \tag{7}
$$

holds off $o(p^2)$ entries by integrality.

Discard rows with more than $o(p)$ exceptions in (7) using a uniform threshold as in Step 1. Keep complete orbits, numbering $h=p/3-o(p)$. On these rows $\phi$ must be injective, since otherwise two rows agree up to a sign on $p-o(p)$ entries, contrary to Step 1. For an orbit $O$, the product of its three target rows is $+1$ except at three columns. Put $g_O(z)=\eta(\prod _ {x\in O}(\phi(x)-z))$. Multiplying (7) over the orbit gives $g_O(\psi(y))=(\prod _ {x\in O}s_x)t_y$ off $o(p)$ columns. Select a single column representing each value in the image $Y$ of surviving columns under $\psi$. Thus $|Y|\gg_r p$ and the same vector $v$, equal to the representatives' column signs on $Y$ and zero elsewhere, satisfies $|\langle g_O,v\rangle|\ge |Y|-o(p)$ for every retained orbit.

Two distinct orbits have six distinct image roots, so the Gram off-diagonal bound is $5\sqrt p$. Consequently

$$
h(|Y|-o(p))^2
\le\sum_O|\langle g_O,v\rangle|^2
\le(p+5(h-1)\sqrt p)|Y|.
$$

The two sides have incompatible orders $p^3$ and $O(p^{5/2})$. This proves the theorem by contradiction. It excludes even vanishing normalized squared error after discarding a vanishing density of arbitrary entries. It gives no explicit value for $\delta_r$.

## 5. Two limits of possible reductions

### Exact equality for a mixed cubic

For $K _ {xy}=\eta(x^2+xy+y^3+1)$ there is also no exact representation (6) with fixed $r$ for all sufficiently large primes. We give a separate proof because this obstruction uses the zero set and could disappear with only $O(p)$ changes.

For all but boundedly many rows, the monic cubic in $y$ is squarefree. Two distinct cubics have at most one common root since their difference is $(x-x')(y+x+x')$. On the column side the monic quadratics in $x$ have distinct linear coefficients and only $O(1)$ columns have a repeated root. The same Weil bound gives all the near-orthogonality properties of Step 1 off these lines, and the full norm is $O(p^{3/4})$. Thus Steps 1–4 up to (7) apply.

Assume (6) holds everywhere. On the trimmed rectangle use $S=st^\top$, $P=\alpha\beta^\top$, $H=H _ \eta$, and entrywise powers. The matrix

$$
R=D^{\circ2}-(S-P)^{\circ2}
$$

has rank at most $r^2+4$ and vanishes wherever (7) holds and $H\ne0$. Delete $o(p)$ rows so each remaining row of $R$ has $o(p)$ nonzeros. Delete the union of the supports of a row basis, losing $o(p)$ columns. Now $|D _ {xy}|=|S _ {xy}-P _ {xy}|=o(1)$ uniformly by the pivot construction in Step 4. Hence $|K _ {xy}-S _ {xy}H _ {xy}|=o(1)$ uniformly and (7) holds everywhere on this rectangle by integrality, including zeros.

The row discriminant is $-4x^3-27(x^2+1)^2$. It is squarefree outside finitely many primes, as is seen by taking its gcd with its derivative over $\mathbb Q$. On squarefree rows the discriminant character is the sign of Frobenius on the roots, by applying Frobenius to the Vandermonde product. Exactly the one-root rows have negative sign. The character sum bound gives $p/2+O(\sqrt p)$ such rows. The column discriminant $y^2-4y^3-4$ gives $p+O(\sqrt p)$ zeros in total by summing the number of roots of each quadratic. Counting roots now gives $p/6+O(\sqrt p)$ three-root rows.

In each such row, apart from boundedly many hitting a repeated-root column, take two zeros in columns $y_1,y_2$. In column $y_1$ take the other zero row $x'$. Its entry in $y_2$ is nonzero by the common-root bound. There are $\gg p$ vertex-disjoint such three-edge paths by greedy selection, since the zero graph has bounded degree. Deleting $o(p)$ rows and columns leaves one intact. In (7) zeros mean $\phi(x)=\psi(y)$, so three zero corners force the fourth. This is a contradiction.

### Projecting a function-field construction

In [BSSZ, §7.3, Lemmas 7.3–7.4 and Theorem 7.7](https://arxiv.org/pdf/2605.28781#page=17), consider the full product set $\mathcal A=PG$ of nonzero sections. Here $P$ is nonvanishing at the rational points and $G$ has zeros only at rational points. The theorem concerns a Laurent series field. To evaluate at a closed point of degree $e$, use a local trivialization and only functions regular there. A unital field map from the entire residue field $\mathbb F _ {q^e}$ into $\mathbb F_p$ is injective and forces $q=p,e=1$. Special values may belong to the prime subfield without such a map.

More generally, when the characteristic is $p$, the full input is invariant under multiplication by $\mathbb F_p^\times$. Under evaluation followed by any $\mathbb F_p$-linear functional, its nonzero image is empty or all of $\mathbb F_p^\times$, with equal multiplicities for every nonzero value. Thus for independent $X,Y$ and such an independent projected $Z$, the product $(X-Y)Z$ is uniform conditional on being nonzero whenever that event has positive probability. There is no nontrivial multiplicative bias. A trace also need not preserve products.

If the curve has genus $g$ and $n\ge1$ rational points, in the stated range $d_P\ge2g-1+n$ and for nonempty $G$, fixing one nonzero section yields

$$
|\mathcal A|\ge |P|=q^{d_P+1-g-n}(q-1)^n\ge q^g(q-1)^n.
$$

For $q=p>2$ and $g\ge1$ this precludes injection into $\mathbb F_p$. The scalar orbit argument concerns the entire input under the specified maps. Arbitrary subselection or nonlinear encoding can change it completely.

## 6. Reproducible checks and scope

Run `python3 -B verify_11.py` in this directory using Python 3.10 or later. The [standard-library script](verify_11.py) produces [the transcript](verify_11.txt) on stdout and a [CSV of signs, lists, norm enclosures and scores](communication_11.csv). There are 48 budget instances over $p=5,7,11,13$. The matrices use the diagonal-filled quadratic character. The four cases per prime are a single list pair, a two-by-two sign block with negative product, its tensor square, and a $2\times3$ block tensored with a $3\times2$ block. In the last case $m=4$ although $u=v=6$.

At cost zero the program enumerates row signs up to global sign and optimizes column signs exactly. At cost $c>0$ the first bit makes an arbitrary two-way split of one side. Maximize the sum of both optimal child scores before normalization, also allowing an unused bit. This recursion exhausts classical deterministic protocols. The sign witnesses use balanced residue classes, so the sender vector is a signed coordinate vector and the receiver vector contains one sign per bucket. Their squared factorization cost is at most the product of the bucket counts. The script checks their inner products, the finite lower estimates for real signs, and the upper estimates using rational lower bounds on $\rho^2$. Bisection tests positive definiteness of $tI-G$ for the smaller Gram matrix $G$ using rational Schur complements. The reported intervals for $\rho^2$ have width below $10^{-9}$.

| Case | Prime | Optimal classical scores at 0, 1, 2 bits | Dense-coding witnesses at 0, 1, 2 qubits |
|---|---:|---|---|
| Single | 7 | $7/18,\ 5/9,\ 7/9$ | $7/18,\ 2/3,\ 1$ |
| Two-by-two | 5 | $1/2,\ 1,\ 1$ | $1/2,\ 1,\ 1$ |
| Tensor square | 5 | $1/2,\ 5/8,\ 1$ | $1/2,\ 1,\ 1$ |
| Opposite shorter sides | 5 | $5/9,\ 2/3,\ 1$ | $4/9,\ 2/3,\ 1$ |

A separate entangled strategy attains the zero-communication bound on each two-by-two block and its tensor square. For the block, share $(|00\rangle+|11\rangle)/\sqrt2$. Alice measures the two real Pauli observables $Z,X$ according to her row. Bob measures $(W _ {1j}Z+W _ {2j}X)/\sqrt2$ according to his column. These square to identity and give correlations $W _ {ij}/\sqrt2$ by the normalized trace pairing. Use independent copies and multiply signs for the square. For both sizes $WW^\top=mI$, and $Z_0=W/\sqrt m$ has $\gamma_2(Z_0)=1$ by factoring with $I$ and using $\Vert Z_0\Vert _ {\ast}=m$. Its score is exactly $\rho=1/\sqrt m$. For other cases the program verifies factorization upper bounds and explicit attainable scores. It does not solve a general entangled optimization problem.

The [earlier exact checks](verify_10.py) and [output](verify_10.txt) cover the orbit identities and cubic zero patterns through $p=1009$. The [earlier numerical block survey](verify_09.py) uses floating point for singular values. Neither finite experiment establishes (L).

**Logical scope.** The communication equivalence concerns differences only. The obstruction in §4 concerns one weighted pullback. A sum of several pullbacks produces mixed terms on squaring. In fact (5) is already an entrywise product of two difference tables. The obstruction proves neither a separation of the two conjectures nor a circuit lower bound. The general local law remains unproved.
