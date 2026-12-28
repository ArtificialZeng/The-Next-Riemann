# Exact split-Hamiltonian Floer barcodes: tensor thresholds, signed endpoint currents and finite-iteration calibration

Unconditional product models in every even dimension. Use contractible Floer complexes over $\mathbb F_2$, flat symplectic tori, and normalize Hamiltonians by zero spatial mean. The persistent Künneth algebra and stability are established theory; the concrete family, signed threshold formula and equal-dynamics/volume countermodel are applications, not claims of priority for that theory.

## 1. Filtered tensor algebra, including the additional Tor bar

Let elementary infinite block $E(a,p)$ consist of a cycle in degree $p$ at action $a$. Let finite block $B(a,\ell,p)$, $\ell>0$, consist of generators $x,y$ in degrees $p,p+1$ and levels $a,a+\ell$, with $\partial y=x$. Its bar is $[a,a+\ell)$ in degree $p$. Finite filtered complexes over a field decompose by filtration-compatible boundary reduction; see [Usher–Zhang 1502.07928 §6](https://arxiv.org/pdf/1502.07928) with trivial Novikov group. Zero-length blocks have no ordinary barcode.

The **sum-filtration** tensor uses level $a+b$ for pure tensors, with usual differential. Then
* $E(a,p)\otimes E(b,q)=E(a+b,p+q)$;
* $E(a,p)\otimes B(b,m,q)=B(a+b,m,p+q)$, and symmetrically;
* $B(a,\ell,p)\otimes B(b,m,q)$ has two finite bars of equal length $\min(\ell,m)$, born at $a+b$ and $a+b+\max(\ell,m)$ in degrees $p+q,\ p+q+1$, respectively.

For the last rule assume $\ell\le m$ WLOG. Basis $x\otimes u,y\otimes u,x\otimes v,y\otimes v$ has levels $a+b,a+b+\ell,a+b+m,a+b+\ell+m$. The first two form a boundary pair. Replace $x\otimes v$ by $\partial(y\otimes v)$, a signed combination of $x\otimes v$ and $y\otimes u$. This invertible filtration-compatible change creates the second pair, also length $\ell$, including tied levels. Omitting that shifted bar loses the persistent Tor term. Compare [Gakhar–Perea 1910.05656, Thms 4.4 and 5.12](https://arxiv.org/abs/1910.05656).

For any $n$ elementary block choices, $s$ finite of lengths $\ell_i$, all with births $a_i$, degrees $p_i$, the all-infinite case has one summed birth and degree. If $s>0$, fix a minimizing finite index $i_0$. Every resulting bar has length $\ell_{i_0}$, and there are $2^{s-1}$ bars with births $\sum_i a_i+\sum_{j\in J}\ell_j$ and degrees $\sum_i p_i+|J|$ for subsets $J$ of the other finite indices. Induct using the two-finite rule beginning at a minimum; tied minimizing choices give the same multiset.

With formal real-exponent $Z^a$ and degree mark $t$, the birth polynomial in this case is
$$
 Z^{\sum a_i}t^{\sum p_i}\prod_{j\text{ finite},j\ne i_0}(1+tZ^{\ell_j}).
$$
The signed birth current evaluates at $t=-1$; signed endpoint boundary additionally multiplies by $1-Z^{\ell_{i_0}}$. Summing over elementary choices gives birth and death data, not just entropy. Chain generator polynomial is the sum of infinite-birth monomials and $Z^a t^p(1+tZ^\ell)$ for finite bars; evaluation at $t=-1$ proves their exact signed endpoint identity. Signed cancellation is not unsigned length information.

## 2. Actual nondegenerate torus Hamiltonians and direct Morse–Floer proof

On $(\mathbb R/\mathbb Z)^{2n}$ with coordinates $x_i,y_i$, flat metric and $\omega=\sum dx_i\wedge dy_i$, let $J$ be Euclidean complex structure with $\omega(v,w)=\langle Jv,w\rangle$. Our convention gives $X_H=J\nabla H$,
$$
 H=\sum_i\epsilon_i(f(x_i)+g(y_i)),\quad
 f(x)=\cos(4\pi x)+\cos(2\pi x),\quad g(y)=\tfrac18\cos(2\pi y).
$$
Mean zero. Action $\int H-\int_{\rm cap}\omega$ has no capping ambiguity. The Floer equation is $\partial_su+J\partial_tu+\nabla H(u)=0$.

**Theorem.** For every positive integer $j$ satisfying $j\max_i\epsilon_i<1/(10\pi)$, every 1-periodic orbit of $jH$ is constant, contractible and nondegenerate; the Floer complex for this constant $J$ is regular with differential exactly the negative-gradient Morse differential over $\mathbb F_2$. The filtration is the critical values. This is a finite-$j$ theorem, not fixed-amplitude asymptotics.

On each factor the gradient is bounded by $j\epsilon_i(6\pi+\pi/4)<1$, excluding nonzero lattice displacement per factor. The block Hessian norm is at most $20\pi^2 j\max\epsilon_i<2\pi$. For a lifted periodic orbit $y$, $\|y_{tt}\|_2\le\|\mathrm{Hess}(jH)\|_\infty\|y_t\|_2$, while Wirtinger's inequality on the mean-zero derivative gives the reverse with $2\pi$; hence constant. Critical points of $f=2u^2+u-1$, $u=\cos 2\pi x$, occur at $u=1,-1,-1/4$ (two points for the latter), with values $2,0,-9/8$. Second derivatives divided by $4\pi^2$ are $-5,-3,15/4$, respectively. For $g$ there are two Morse critical points. The stationary linearization $J\mathrm{Hess}(jH)$ invertible with norm $<2\pi$ implies by exponential spectral mapping no return eigenvalue one.

To see the differential directly, for a contractible Floer cylinder $u(s,t)$ let $\xi=\partial_tu$, of zero mean in the flat trivialization (lift each time loop). Differentiate:
$$
 (\partial_s+J\partial_t+S(s,t))\xi=0,\quad S=\mathrm{Hess}(jH)(u(s,t)).
$$
For compactly supported smooth vector functions $\Phi$, integration by parts and constancy/skew symmetry of $J$ yield $\|(\partial_s+J\partial_t)\Phi\|_2^2=\|\partial_s\Phi\|_2^2+\|\partial_t\Phi\|_2^2$; the cross term integrates to zero. If mean-zero in $t$, this is $\ge(2\pi)^2\|\Phi\|_2^2$. By cutoff in $s$ and the asymptotic convergence of Floer cylinders at nondegenerate stationary ends (in particular uniformly vanishing derivatives), apply the bound to $\xi$. Explicitly the cutoff residual is the cutoff derivative times $\xi$, tending to zero in $L^2$ as the cutoff expands. Thus $(2\pi-\|S\|_\infty)\|\xi\|_2=0$, so all cylinders are negative-gradient trajectories.

The separated one-dimensional gradients are Morse–Smale: whenever stable and unstable manifolds in a circle meet, their tangent sums span the circle (or they are two different disjoint points); product preserves transversality. The zero Fourier mode of the linearization is its Morse–Smale operator and surjective. Mean-zero modes are invariant because $S$ now depends only on $s$. On them the same estimate gives coercivity for $D=\partial_s+J\partial_t+S$ and $D^*=-\partial_s+J\partial_t+S$. The $L^2$ lower bound together with the free operator norm identity gives closed range in $L^2$ with Sobolev domain $W^{1,2}$; an $L^2$ annihilator solves the adjoint equation and by local elliptic regularity and cutoff satisfies $(2\pi-\|S\|_\infty)\|\chi(s/R)h\|_2\le R^{-1}\|\chi'(s/R)h\|_2$, hence zero. Thus mean-zero operator is invertible, regularity holds for this very $J$. Sphere bubbling excluded by $\pi_2=0$. The Morse trajectory bijection and regularity give equal counts mod 2. Grades reported in Morse grading, shift by $-n$ for the centered convention. No filtration shift. Unit-time $jH$ generates the $j$-fold iterate.

## 3. Closed-form threshold atlas and exact norms

The $f$-circle has two minima at $-9/8$ and maxima 0 and 2. Each maximum has two adjacent downhill arcs to distinct minima, giving the same sum of minima as boundary over $\mathbb F_2$. Thus infinite degree-0 at $-9/8$, degree-1 at 2, and finite degree-0 $[-9/8,0)$. For $g$, two arcs from maximum to minimum cancel, so only degree-0 and degree-1 infinite births $-1/8,+1/8$. Split trajectories of index difference one move in exactly one circle factor by transversality and positive index drop, hence the product differential is the tensor differential.

For one torus factor of amplitude $c=j\epsilon_i$ the four infinite and two finite bars are:

| degree | birth | death |
|---:|---:|---:|
|0|$-10c/8$|∞|
|1|$-8c/8$|∞|
|1|$15c/8$|∞|
|2|$17c/8$|∞|
|0|$-10c/8$|$-c/8$|
|1|$-8c/8$|$c/8$|

Both finite bars length $L_i=9c/8$. For threshold $\eta\ge0$, $r=\#\{i:L_i>\eta\}$, exact long finite-bar count and degree polynomial are
$$
 N_{>\eta}=\frac{4^n}{2}(2^r-1),\qquad N_\infty=4^n,\qquad P_{>\eta}(t)=(2^r-1)(1+t)^{2n-1}.
$$
Choose a nonempty subset $S$ of the $r$ good factors to be finite, the rest infinite. Block choices contribute $2^{|S|}4^{n-|S|}$ times $2^{|S|-1}$ tensor bars, equal to $4^n/2$ per subset. The degree polynomial multiplies $(1+t)^{|S|}$ from finite factors, $(1+t)^{2(n-|S|)}$ from infinite and $(1+t)^{|S|-1}$ from Tor. Empty subset gives $4^n$ infinite. Critical count $8^n$, finite count $(8^n-4^n)/2$, exactly accounting for endpoints. At a threshold the count jumps at the explicit equality $L_i=\eta$; for individual tensor finite blocks, increasing one amplitude through another gives the **actual** birth/death corner at $\min(L_i,L_j)$ with the second birth $\max(L_i,L_j)$. These are exact barcode walls of split perturbations, not merely rational radial resonances. For each fixed $n$, finite iterations scale every endpoint by $j$; dimension growth is not entropy growth under unbounded iteration.

The fundamental and point infinite births are $17\sum c_i/8$ and $-10\sum c_i/8$. Thus for this normalized path (and by aspherical spectral duality for its spectral norm)
$$
 \gamma=\frac{27}{8}\sum_i c_i,\qquad \beta=\frac98\max_i c_i.
$$
The boundary-depth maximum is attained by choosing one largest finite factor and infinitely persistent choices in all other factors.

## 4. Same dynamics, same total volume, distinct persistence

For any positive $c_i'$, rescale simultaneously $\omega_i,H_i\mapsto c_i'\omega_i,c_i'H_i$. Vector fields and every iterate are unchanged by definition. $J$ remains compatible and the Floer equation unchanged; the factor actions multiply by $c_i'$. Mean normalization unchanged as means vanish. No need to impose smallness in the old metric. For $n=2$ and equal original amplitude $c$, $L=9c/8$, choose multipliers $(2,1/2)$, preserving total volume. The pair of lengths is now $(2L,L/2)$. At threshold $\eta=3L/4$ the original has 24 long finite bars, rescaled has 8, both 16 infinite. The spectral norm changes from $27c/4$ to $135c/16$, boundary depth from $9c/8$ to $9c/4$. All diffeomorphism dynamics and entropy identical. A scalar volume normalization does not remove split dependence. This does not refute a conjecture specifically fixing the entire symplectic form.

## 5. Perturbation stability and scope

For a normalized time-periodic perturbation $K$ set $\delta=\int_0^1\|K_t-H_t\|_\infty dt$. By [Usher–Zhang Cor.1.5](https://arxiv.org/pdf/1502.07928), bottleneck distance at each nondegenerate $j$-iterated endpoint is at most $j\delta$, using time-periodic generators $H^{(j)}_t=jH_{jt}$ and similarly for $K$. A matched pair of finite intervals has lengths differing by at most $2j\delta$; unmatched intervals have length at most $2j\delta$. Hence for $\eta>2j\delta$
$$
 N^{H^{(j)}}_{>\eta+2j\delta}\le N^{K^{(j)}}_{>\eta}\le N^{H^{(j)}}_{>\eta-2j\delta}.
$$
Optimum matching exists for finite ordinary barcodes, so strict counts work also at threshold ties. If the reference endpoints are separated from the threshold band, the count is exactly the reference count, degree by degree. This does not assume nonsplit continuation preserves tensor factors. Applied to a kicked path, use concatenated generator and its integral difference; do not silently replace a noncommuting product by Hamiltonian sum. For high-dimensional positive topological entropy with zero absolute barcode entropy we refer to the actual Çineli example recorded in [Gong 2606.19071 §1](https://arxiv.org/html/2606.19071v1) and [Çineli–Ginzburg–Gürel 2507.13215 §2.1](https://arxiv.org/html/2507.13215v1); no new such example on our small torus (which has different dynamics) is asserted.

The exact verifier implements independent Gaussian elimination on actual tensor Morse boundaries including $T^8$, checks thresholds and signed endpoints, and validates rational amplitude/iteration scaling. This is supporting algebra; the analytical argument, not the finite check, identifies Floer with Morse here.
