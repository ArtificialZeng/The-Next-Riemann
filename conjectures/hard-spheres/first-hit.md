# The first collision feels the common origin

**Proposed theorem for the actual deterministic gas. Proof draft for review.** This was derived after the experiments. It concerns a different, early observable from [08](proposal.md). It exposes a failure of the independent-rate assumption at time zero and quantifies the scale on which that failure persists.

Let $d=N^{-1/2}$ and use the equilibrium preparation in 08, with $m\to\infty$ and $m/N\to0$. Put

$$
\tau=\inf\lbrace t:S _ {N,m}(t)<1-m/N\rbrace .
$$

This is the first collision between an initially changed and an unchanged label in either gas, almost surely. Prior to such a collision the unchanged subsystem has exactly the same path in both worlds. A simultaneous first cross-contact producing identical impulses has zero probability. One may see this by conditioning on the other world and the unchanged subsystem. The changed subsystem in the second world evolves in isolation until contact. With fixed admissible initial positions, multiplying all its Gaussian velocities by a common positive scalar reparametrizes this isolated flow in time. At any fixed positive time, its piecewise straight paths with nonzero speeds spend zero length of time on the finitely many relevant contact surfaces of the given unchanged positions. Integrate over the continuous common radial variable. The exceptional zero velocities and singular trajectories have probability zero by absolute continuity and invariance of the isolated equilibrium measure.

Take independent standard Gaussian vectors $V,\widetilde V,U$ in three dimensions. Set $g=V-U$, $\tilde g=\widetilde V-U$. For $x>0$ let

$$
D_x(g)=(B_1+[0,x]g)\setminus B_1,\qquad
f(x)=\mathbb E |D_x(g)\cup D_x(\tilde g)|/x ,
$$

where $B_1$ is the closed unit ball and bars denote volume. Then, for $a>0$ and $m/\sqrt N\to b\in[0,\infty]$,

$$
\boxed{\quad\Pr(m\tau>a)\ \longrightarrow\ \exp[-a f(a/b)]\quad} \tag{1}
$$

with $f(0)=6\sqrt\pi$ and $f(\infty)=8\sqrt\pi$. At the critical scale $0<b<\infty$ this law is not exponential. Two independent collision clocks predict only the second endpoint, $8\sqrt\pi$, at every scale.

## 1. A geometric computation

The volume of one swept tube outside its starting ball is $\pi x|g|$. At large $x$, for nonparallel rays the intersection of their infinite tubes is bounded. Hence the intersection volume divided by $x$ vanishes almost surely and is dominated by $\pi|g|$. This gives $f(\infty)=2\pi\mathbb E|g|=8\sqrt\pi$.

As $x\downarrow0$, use radial coordinates around the initial ball. In a direction $n$ the outer radius of one capsule is the maximum over $0\le s\le x$ of $s n\cdot g+\sqrt{1-s^2(|g|^2-(n\cdot g)^2)}$ for $x|g|<1$. Its derivative at zero from the right is $(n\cdot g) _ +$. The union uses the larger radius. The single-volume bound permits averaging after taking the derivative. Therefore

$$
f(0)=4\pi\mathbb E\max(0,X-Z,Y-Z)
=4\pi\mathbb E\max(X,Y,Z)=6\sqrt\pi ,
$$

where $X,Y,Z$ are independent standard normals. The last expectation equals half the expected range by symmetry. For three numbers the range is half the sum of the three pairwise absolute differences, each with expectation $2/\sqrt\pi$. Continuity at finite positive $x$ follows from continuous motion of the capsules and domination. The different endpoint values prove the nonexponential claim.

## 2. Replacing the first hit by a straight-flight encounter

Write $t=a/m$. A mixed pair consists of one initially changed and one unchanged label. In each world mark a pair if their initial free flights would touch by $t$ in the torus. Mark it in the union if either world marks it. We show that the probability of no marks differs from $\Pr(\tau>t)$ by $o(1)$.

Here are the equilibrium estimates used below. Write $v_d=4\pi d^3/3$. For fixed $k$, the joint density of $k$ specified initial positions is $1+O_k(Nv_d)$ uniformly on internally admissible configurations, and zero elsewhere. To see this, start from equilibrium of the remaining particles alone. Inserting $k$ prescribed positions costs at most $kNv_d$ in failure probability by uniform one-point marginals. Integrating the insertion probability over the prescribed positions gives a normalizing factor also within $O_k(Nv_d)$ of one, including exclusions among those $k$. The estimate extends to inward limits at contact by dominated convergence. Given two positions, the density of the remaining gas relative to its isolated equilibrium is bounded above by $(1-2Nv_d)^{-1}$, on its allowed support.

For a fixed pair the probability of a straight-flight mark in one world is at most $C d^2 t$ by the tube volume, also with an extra factor $1+|V|+|U|$ in the expectation. Condition on the pair's initial data. Until one of the two hits an outsider, the outsiders evolve in isolation. For a prescribed straight path of speed $v$ the probability of any outsider encounter by $t$ is at most

$$
C N d^2 t (1+|v|).
$$

Indeed, under isolated equilibrium each outsider has uniform position and Maxwell velocity at each time. Count inward crossings of the moving contact sphere by integrating its incoming normal speed over the surface and over time. The conditional density bound above then transfers this upper bound to the actual initial distribution. One can implement the crossing bound by a layer of thickness $\epsilon$ outside contact, integrating inward speed divided by $\epsilon$ and applying Fatou's lemma as $\epsilon\downarrow0$. Grazing and simultaneous hits have zero measure. Thus a straight-flight mark lost to a prior collision of an endpoint with an outsider costs at most $C d^2 t^2$ per pair in each gas.

In the other direction count actual collisions of the pair in $[0,t]$ that have an earlier collision involving an endpoint. At equilibrium reverse time. The expected count equals that of pair collisions followed by such a collision within the remaining interval. At an equilibrium collision the outgoing flux measure per unit time is

$$
d^2\thinspace p_2(q,q+dn)\thinspace dq\thinspace dn\thinspace[(w-v)\cdot n] _ + M(dv)M(dw),
$$

where $p_2$ is the two-position density at contact. Given the contact positions, the outsiders have precisely the conditional exclusion law above. This flux formula follows by parameterizing a regular outgoing segment by contact time, contact point and outgoing velocities. The normal coordinate contributes the normal relative speed to the Jacobian. Free flow and specular reflections preserve volume and the Maxwell weight. For a direct counting argument integrate over the contact cross section times elapsed time up to $t$, transporting the state by the flow. Each regular preimage counts a collision. Partition by finite regular collision itineraries and add the nonnegative integrals. Exceptional multiple or grazing contacts have zero flux.

The same outsider bound, integrated against this flux, costs $C d^2t^2$ per pair. A repeated contact with the same partner before any outsider encounter requires relative travel at least $1-2d$ to another periodic image, since the outgoing straight segment leaves the initial ball. Its integrated Gaussian tail costs $o(d^2 t^2)$. Thus any actual collision missed by the free-flight test costs at most the same order per pair. Summing both error directions over two worlds and $m(N-m)$ mixed pairs gives $O(mt^2)=O_a(1/m)$. The two worlds need not be independent for this union bound.

## 3. Poisson limit for the union of free-flight marks

Let $Z$ count marked mixed pairs, counting a pair only once even if both worlds mark it. With independent uniform positions and imposing the initial exclusion within the pair, its mean mark probability is

$$
p=d^3\thinspace\mathbb E|D _ {t/d}(g)\cup D _ {t/d}(\tilde g)|+o(d^2t)
=d^2 t\thinspace f(t/d)+o(d^2 t).
$$

Here the exclusion is an indicator, without renormalization. Projection of a tube to the torus causes no error if $d+t\max(|g|,|\tilde g|)<1/2$. Outside that event use the sum of the tube volumes and the Gaussian tail. Orientation of both relative velocities can be reversed without changing the volume.

In the $k$-th factorial moment of $Z$, ordered disjoint pairs contribute $(m) _ k(N-m) _ k p^k(1+o(1))$, where the subscript denotes a falling factorial. Indeed, before cross-exclusions, the $k$ anchors of these pairs are independent uniform translations even conditional on all marks and within-pair displacements. Cross-exclusions therefore cost relative $O_k(d^3)$. Apply the fixed-marginal estimate of §2.

For any connected component with $u$ changed and $v$ unchanged labels, keep only a spanning tree of its edges. Conditional on velocities, integrate leaf positions along the tree. Each edge costs at most $\pi d^2 t(|g|+|\tilde g|)$, since initial overlap is excluded. All fixed products of the velocity factors have finite expectations. Including choices of labels, the component costs at most

$$
C _ {k,a} m^u N^v (Nm)^{-(u+v-1)}
=C _ {k,a} m^{1-v} N^{1-u}.
$$

Every nonsingle-edge component contributes $o(1)$ since both label counts diverge and at least one of $u,v$ exceeds one. Multiply these bounds for the finitely many components using the uniform joint density bound. The factorial moments therefore converge to those of a Poisson law of mean $a f(a/b)$. Bonferroni bounds on $\Pr(Z=0)$ give (1).

## 4. What it rules out

For fixed $N$ large enough for these density bounds and fixed $1\le m<N$, the right derivative of $\Pr(\tau\le t)$ at zero is

$$
m(N-m)d^2\frac{3}{2\sqrt\pi}
\int _ {\mathbb S^2}p_2(0,dn)\thinspace dn.
$$

This follows by the same radial calculation with the contact density, since two distinct marks and the replacement errors cost $O_N(t^2)$. A sum of the two separate incoming rates gives the identical expression with $2/\sqrt\pi$ in place of $3/(2\sqrt\pi)$. The ratio is exactly $3/4$, even before passing to the limit. The same ratio holds for the initial expected number of newly changed labels per unit time, since a second change requires another contact.

The early-time discrepancy disproves an independent-clock description uniform down to time zero. It does **not** disprove 08. Even at the critical scale the first extra loss has mass $1/N$, and a vanishing time layer can have a different instantaneous rate. For the bulk transition one must control repeated correlations after later collisions and decide whether their combined effect survives for times of order $\log(N/m)$.
