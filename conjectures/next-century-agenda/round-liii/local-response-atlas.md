# A marked-response separation inside actual Hamiltonian Floer theory

## 1. Carrier and convention

Let $M=\mathbb T^{2n}=\mathbb R^{2n}/\mathbb Z^{2n}$, $n\ge2$, with standard symplectic form and volume one. We use $\iota_{X_H}\omega=-dH$, action $\mathcal A_H(x)=\int H_t(x(t))dt-\int_{D^2}u^*\omega$, and filtration by increasing action. Work in the contractible component with field coefficients, and grade so small Morse Hamiltonian action filtration gives ordinary sublevel Morse homology. All cappings have the same action and index since $\pi_2(M)=0$. Subtracting the spatial mean at each time normalizes the Hamiltonian and translates all barcode endpoints. Throughout, $\gamma=c([M],H)-c([pt],H)$ (Poincaré duality); $\beta$ is the maximum finite bar length, zero if none.

**Theorem (actual local-response separation).** For every finite integer $Q\ge1$, there are Hamiltonian maps $\varphi,\psi$, the same nonnegative locally supported smooth bump $K$, and $s_0>0$ such that every unmarked Floer barcode, spectral invariant, boundary depth and spectral norm of the two unperturbed maps agree at **all** iterates. Yet for $1\le k\le Q$, $0\le s\le s_0$, the unnormalized barcode of $(\psi\circ\varphi_{sK}^1)^k$ is constant in $s$; the unique top-class infinite bar of $(\varphi\circ\varphi_{sK}^1)^k$ shifts by precisely $ks$, with all others fixed. The spectral norm changes by precisely $ks$ in one system and not the other.

This is an actual Hamiltonian example, not just an abstract persistence diagram. Unmarked persistence does not determine local response. It does not prove nonimplication between dynamical conjectures.

## 2. Constructing the two systems

Write $m=2n$, coordinates $z_i\in\mathbb R/\mathbb Z$, and put
$$
 H(z)=\sum_{i=1}^m\epsilon_i\cos(2\pi z_i),\qquad \epsilon_i=\epsilon 2^{-i}.
$$
The critical points are precisely $z_i\in\{0,1/2\}$. They are Morse and have distinct values (finite binary sums), with unique maximum $o=0$, minimum $z=(1/2,\ldots,1/2)$. There are exactly $\binom m j$ of Morse index $j$. Choose $\epsilon>0$ sufficiently small that $QH$ lies in the standard small autonomous regime of the Morse–Floer identification and
$$
 Q\sup|X_H|<1,\qquad Q\sup\|DX_H\|<2\pi.
$$
Here norms use the flat metric. The first bound excludes noncontractible periodic trajectories of periods $k\le Q$. The second excludes all nonconstant contractible periodic trajectories in that period range. Indeed lift a contractible orbit to a $k$-periodic $y$ in Euclidean space; the vector $v=\dot y$ has mean zero and derivative $\dot v=DX_H(y)v$. The sharp circle Poincaré inequality gives
$$
 (2\pi/k)^2\int|v|^2\le\int|\dot v|^2\le\sup\|DX_H\|^2\int|v|^2.
$$
Thus $v=0$. Each constant orbit is nondegenerate as a fixed point of the $k$-fold map: the eigenvalues of $kDX_H$ have modulus strictly less than $2\pi$, with none zero, so its exponential has no eigenvalue one.

Let $T$ be translation by $(1/4,\ldots,1/4)$ on the torus, and $H'=H\circ T^{-1}$; their critical sets are disjoint. Define $\varphi=\varphi_H^1,\ \psi=\varphi_{H'}^1=T\varphi T^{-1}$. The translation is a symplectic coordinate change, **not** being offered as a Hamiltonian map (it has nonzero flux). Both actual maps come from Hamiltonians. Translation induces the identity on homology and sends capped loops, actions and Floer complexes for $kH$ to those for $kH'$ at every $k$, with compatible almost complex structures. This proves the first assertion for every iterate, using stability for degenerate iterates.

Choose an open Darboux neighborhood $U$ of $o$ with compact closure disjoint from all other critical points of $H$ and all critical points of $H'$. Take smooth $0\le K\le1$ supported in $U$, identically 1 on a smaller neighborhood of $o$. Near **each** critical point of either Hamiltonian $K$ is constant, zero except at $o$, so its Hamiltonian time-one flow is the identity there. Thus the perturbed maps agree with the original maps in neighborhoods of these critical points. For every fixed $k\le Q$, the perturbed iterate agrees with the original iterate on possibly smaller neighborhoods of the finitely many critical points (choose them so all first $k$ unperturbed trajectories at the kick times remain in the larger neighborhoods). All their derivatives and fixed points there are unchanged. On the compact complement the continuous function $d(F^k(x),x)$, $F=\varphi$ or $\psi$, has a strictly positive minimum. Uniform continuity of the $k$-fold maps in $s$ excludes new fixed points there for sufficiently small $s$. Taking the minimum over the finitely many $k,F$ gives one interval $[0,s_0]$ with no new periodic orbit of any of those periods.

## 3. Exact persistence response

Represent one iteration by running $sK$ first and $H$ second with smooth time reparametrizations of unit integrals, then repeat $k$ times. Every contractible periodic orbit in this window is stationary throughout both pieces and its cap is constant. Hence unnormalized actions at critical points $p$ are exactly
$$
 kH(p)+ksK(p),\qquad kH'(p)+ksK(p).
$$
For $H'$ all bump values are zero. For $H$ only the top action changes by $ks$. Both $H,H'$ have mean zero, so normalized actions subtract $ks\bar K$, where $\bar K=\int_M K\,d\mathrm{vol}$. Reparametrizing the total interval to length one does not alter these integrals.

The Conley–Zehnder degrees at these orbits remain the original small-Morse degrees: the family is nondegenerate for all $s\in[0,s_0]$, and degree is locally constant. In degree $j$ there are precisely $\binom m j$ generators and Floer homology has the same dimension. A finite chain complex whose chain dimensions equal homology dimensions in every degree has zero differential, since
$$
 \dim C_j-\dim H_j=\operatorname{rank}\partial_j+\operatorname{rank}\partial_{j+1}.
$$
The barcode is the collection of infinite intervals starting at these actions in their Morse degrees; there are no finite bars. The fundamental and point classes are uniquely represented in their degrees. Therefore
$$
 \begin{aligned}
 \gamma(\varphi^k)&=\gamma(\psi^k)=2k\sum_i\epsilon_i,\\
 \gamma((\varphi\circ\varphi_{sK}^1)^k)&=2k\sum_i\epsilon_i+ks,\\
 \gamma((\psi\circ\varphi_{sK}^1)^k)&=2k\sum_i\epsilon_i,\qquad\beta=0\text{ for all four}.
 \end{aligned}
$$
The top-degree ordinary bottleneck distance between unnormalized base and perturbed barcodes is respectively $ks$ and $0$. In the normalized convention the first system has top-degree displacement $ks(1-\bar K)$ and all other births displacement $-ks\bar K$; the second has only the global translation $-ks\bar K$. The observation window $Q$ is arbitrary **but the systems and smallness interval depend on $Q$**. One must not pass to $Q\to\infty$ for a fixed map.

## 4. Visit-count response and limits of detection

For fixed $k$, on an open interval where all $k$-periodic orbits are nondegenerate, label their smoothly continuing branches $x_\ell(s)$ at the kick entrances. Stationarity of the capped action functional along these branches cancels the derivative in the loop variable. Differentiation of the generating Hamiltonian in the kick segments gives
$$
 \frac{d}{ds}\mathcal A_{s,k}(x_s)=\sum_{j=0}^{k-1}K(x_{s,j}),
$$
because $K$ is conserved along its autonomous kick flow. In the normalized convention subtract $k\bar K$. With $0\le K\le1$, the derivative is between zero and the number of visits to $\operatorname{supp}K$. For any spectral invariant, spectrality and local continuity force its action to be one of these finitely many smoothly varying functions; at a differentiability point its derivative lies between the smallest and largest derivatives among active equal-action branches. Indeed choose a sequence of increments tending to zero along which one branch realizes the selector, use the finite number of branches to pass to a subsequence, and differentiate that branch. The same argument applies locally to continuous choices of finite barcode endpoints away from diagonal births/deaths. No selection differentiability at all degenerate parameters is asserted.

An upper slope bound is not a lower response bound: orbits may enter the support where $K=0$; a visited orbit can also carry no selected infinite bar. A common change of all unnormalized actions produces a mere filtration translation with zero $\gamma$ or $\beta$ response. The example above shows one cannot infer the actual response even from the full unperturbed iterate atlas. Neither it nor the zero-visit implication proves existence of an informative response for every open set. The missing lower bound uniform in the relevant iteration parameters is the decisive open reduction step.

## Dependencies and verification

Only standard aspherical Hamiltonian Floer foundations enter the example: nondegenerate construction, Morse–Floer small-autonomous identification (hence grading), PSS homology identification and spectrality/duality; see [Schwarz, *On the action spectrum for closed symplectically aspherical manifolds*, Pacific J. Math. 193 (2000), 419–461](https://msp.org/pjm/2000/193-2/pjm-v193-n2-p09-p.pdf), and Salamon's *Lectures on Floer homology* (IAS/Park City 1999). Exact chain dimensions and action arithmetic are reproducible in verify_local_response.py. Verification checks formulas, not analytic Floer compactness or the proof.
