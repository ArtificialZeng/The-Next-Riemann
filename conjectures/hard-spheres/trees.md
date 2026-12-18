# Why there are two trees, and why their constants exist

[Candidate 08](proposal.md) proposes a law for a deterministic gas. This note gives a heuristic for the passage from mechanics to two trees and proof drafts **within the branching model**. The passage itself remains conjectural.

## 1. Why one collision produces three descendants

Call the shared part of the two gases the survivors. Suppose a changed trajectory in copy A hits a survivor. There are now two changed outgoing trajectories in A. In B, the other version of the struck particle continues on its old trajectory, but it has also lost its partner in A. Count each changed trajectory in its own copy. One becomes three, with velocities $v',w',w$. The numbers of changed labels in each gas always agree. This explains the factor $1/2$ in $A_m$. An initially changed label starts two trajectories.

At positive disrupted fraction consider the density $M(v)u_t(v)$ of survivors in a spatially homogeneous kinetic approximation. The equilibrium density in each copy is $M$. A surviving pair collides simultaneously in both copies, so that collision is counted once. A survivor can also be struck by a changed trajectory from **either** copy. Under a factorization assumption at collision, reversibility of the velocity kernel therefore gives

$$
\partial_t u_t(v)
=\int [u_t(v')u_t(w')-u_t(v)u_t(w)-2u_t(v)(1-u_t(w))]\thinspace dK_v.
$$

The right side simplifies to $\int[u'u _ {\ast}'+uu _ {\ast}-2u]\thinspace dK_v$. This is the backward generating equation for B in the proposal. Linearizing in $1-u$ gives $L$. If one simply counts both gases' collision rates independently even on the shared part, the first two terms would be wrong.

For an initially constant small changed fraction $p$, the tree survival formula is $\mathbb E_v(1-p)^{Z_B(t)}$ with $Z_B$ the number of B particles. The linear average $e^{tL}1$ has leading term $e^{\lambda t}h/c$ by the spectral argument below. The scale $p e^{\lambda t}/c$ is suggested by projecting the constant function on $h$. The forward tree in a single experiment instead starts with random amplitude $A_m$. Matching the small-density amplitude to the backward profile suggests the formula in 08. These formal arguments do not establish that the two copies factorize on a growing time interval or that matching introduces no additional shift.

## 2. Spectral calculation

Use $M$ as probability measure and write $Ku(v)=\pi\int|v-w|u(w)M(dw)$, $Gu(v)=\int(u(v')+u(w'))dK_v$, and $\nu=K1$. Then $L=G+K-\nu$. The identity

$$
\langle u,Lu\rangle_M=
2\langle u,Ku\rangle_M-
\tfrac14\iint [u'+u _ {\ast}'-u-u _ {\ast}]^2\thinspace M(dv)dK_v \tag{1}
$$

follows by exchanging the two particles and changing pre- to post-collision variables with $\omega\mapsto-\omega$. The Jacobian has absolute value one and energy is conserved. In particular

$$
\lambda\le2\Vert K\Vert _ {\rm HS}=2\pi\sqrt6 .
$$

For details about the operator, $K$ is Hilbert–Schmidt. The gain $G$ is bounded and symmetric on $L^2(M)$. Indeed given $v,w$ the outgoing relative direction is uniform on the sphere under normalized impact measure, by the substitution $\cos\theta\mapsto1-2\cos^2\theta$ on the incoming hemisphere. The two outgoing marginals coincide. For the first one, decompose $w$ along $\omega$ and its perpendicular plane and integrate the latter out. Writing $y=v-r\omega$, $r>0$, gives the gain kernel against Lebesgue measure

$$
\frac{2}{\sqrt{2\pi}|v-y|}\exp[-(y\cdot\omega)^2/2].
$$

Conjugating by the square root of the Maxwell density gives the symmetric kernel

$$
\frac{2}{\sqrt{2\pi}|v-y|}
\exp\left[-\frac{|v-y|^2}{8}
-\frac{(|v|^2-|y|^2)^2}{8|v-y|^2}\right].
$$

The first exponential alone times $1/|v-y|$ is integrable in the difference variable in dimension three. Hence $L$ is self-adjoint on the domain of multiplication by $\nu$, and (1) extends to the form domain. Its spectral projection on $[\epsilon,\infty)$ has finite rank for each $\epsilon>0$. Otherwise take an orthonormal sequence in that subspace and use compactness of $K$ in (1).

For a lower bound compress $L$ to the orthonormal pair $1,(|v|^2-3)/\sqrt6$. Both cancel the square in (1). The matrix is

```math
8\sqrt\pi
\begin{pmatrix}1&1/(2\sqrt6)\\1/(2\sqrt6)&-1/24\end{pmatrix}.
```

To check it, weight independent Maxwell velocities by $|v-w|$ and renormalize. The center $P=(v+w)/2$ remains independent of $R=v-w$ with covariance $I/2$. Now $|R|^2/2$ has a chi-square law with four degrees of freedom. Thus $\mathbb E(|v|^2-3)=1/2$. The mixed centered product has expectation $\mathbb E(|P|^2+|R|^2/4-3)^2-\mathbb E(P\cdot R)^2=3/2+2+1/4-4=-1/4$. Consequently

$$
\boxed{14.7265<8\sqrt\pi\frac{23+\sqrt{721}}{48}\le\lambda\le2\pi\sqrt6<15.3906.}
$$

The positive maximum is an isolated eigenvalue. The positive off-diagonal kernel of $K$ makes the Rayleigh quotient strictly increase under absolute values for a real sign-changing eigenfunction. The equation $(\lambda+\nu)h=(G+K)h$ makes a nonnegative maximizer strictly positive almost everywhere. Orthogonality rules out a second independent top eigenfunction, so $h$ is radial by rotational symmetry.

## 3. Bounds on the eigenfunction

Take the positive version from the integral equation. It is locally bounded, since the displayed conjugated kernel has bounded row $L^2$ norms and $K$ grows at most linearly on $L^2(M)$. Also $Kh/(\nu+\lambda)$ has positive infimum. Its numerator is continuous and positive everywhere, and divided by $\pi|v|$ tends to one at infinity by the normalization of $h$. For a polynomial upper bound put $H(v)=1+|v|^4$. As $|v|\to\infty$,

$$
\frac{GH(v)}{\nu(v)H(v)}\longrightarrow\int_0^1 (x^2+(1-x)^2)\thinspace dx=\frac23,\qquad
\frac{KH(v)}{\nu(v)H(v)}\longrightarrow0.
$$

Indeed the two outgoing energy fractions tend in law to $x,1-x$ for uniform $x$ by uniform relative direction. Conservation and the Gaussian partner distribution give domination after normalizing by $|v|^5$. Thus $(\lambda-L)H\ge0$ outside a sufficiently large ball. Enlarge the ball so that the compression of $2K$ to the exterior has operator norm less than $\lambda$ by its Hilbert–Schmidt tail. Choose $a$ large enough that $h-aH\le0$ inside. For $b=(h-aH) _ +$ we have

$$
0\ge\langle b,(\lambda-L)(h-aH)\rangle\ge
\langle b,(\lambda-L)b\rangle\ge
(\lambda-\Vert 2K _ {\rm exterior}\Vert )\Vert b\Vert ^2.
$$

The middle inequality uses the nonnegative off-diagonal kernel. This proves $0<c_0\le h(v)\le C(1+|v|^4)$.

## 4. The branching limits

For either tree $L$ acts on sums of test functions by the first-moment rule. Explosion is excluded by stopping after a fixed number of events and using the weight $H_2=1+|v|^2$. Conservation gives $LH_2=2K H_2\le C H_2$. Each event increases the population by at least one, and the expected stopped total weight on finite intervals is bounded by Gronwall. The same upper drift bound holds for $1+|v|^{2p}$, $p\ge2$ integral, by the argument of §3 with $2/(p+1)<1$ replacing $2/3$.

For precision about the martingale, write $T_t f(v)=\mathbb E_v\sum f(v_i(t))$ for $f\ge0$. For either tree this agrees $M$-almost everywhere with $e^{tL} f$ for $f\in L^2(M)$ nonnegative. Conditioning on the first event yields the nonnegative series by genealogical depth with free propagator $e^{-\nu t}$ and gain $G+K$ for F. For B these are $e^{-2\nu t}$ and $G+K+\nu$. The latter gain includes an unchanged child. Summing over chains of such unchanged children inserts the series $\sum _ {j\ge0}(\nu t)^j/j!$ on each free interval and recovers the F series. All terms are nonnegative. The F series converges in $L^2(M)$ by boundedness of $G+K$ and the usual factorial time-simplex bound, identifying the bounded perturbation semigroup.

Thus $e^{-\lambda t}\sum h(v_i(t))$ is a nonnegative martingale for Maxwell initial velocity. All descendants have absolutely continuous intensity by the semigroup result. Let $Q(v)$ be the event rate times the mean squared change of total $h$ in one event at $v$. It belongs to $L^2(M)$ by the polynomial bound. The expected integrated squared jumps of this martingale are bounded by

$$
\int_0^\infty e^{-2\lambda s}\langle1,e^{sL}Q\rangle\thinspace ds\le \Vert Q\Vert _ 2/\lambda .
$$

The compensator formula follows by conditioning on the exponential clocks, first stopped and then by monotone convergence. This proves $L^2$ convergence, so $\mathbb E W_F=\mathbb E W_B=1$ and both conditional means are $h(v)$ for $M$-almost every $v$.

To see strict positivity let $p(v)$ be the probability of a positive terminal weight starting at $v$. Its Maxwell average is positive. At an event both trees include a child of velocity $w$ with probability at least $1/2$. Hence $p(v)\ge Kp(v)/(2\nu(v))$, with a positive uniform lower bound by the argument for $Kh$. Conditional on the population at time $t$, future subtrees are independent. The probability that all terminal weights vanish is at most $(1-\inf p)^{Z(t)}$ using the essential infimum. The population tends to infinity almost surely since the rates are bounded below and explosion is excluded. This proves positivity. In particular $\Phi$ decreases continuously from one to zero.

All statements in §§2–4 concern the ideal trees. They give no control by themselves over dynamical correlations between two deterministic gases at times of order $\log N$.
