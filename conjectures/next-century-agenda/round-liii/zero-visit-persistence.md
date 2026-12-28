# Zero-visit persistence rigidity for kicked Hamiltonian maps

## 1. Conventions and carrier

Let $(M^{2n},\omega)$ be closed connected symplectically aspherical, with $\omega|_{\pi_2}=c_1|_{\pi_2}=0$. Work over a field, in contractible Hamiltonian Floer theory, with $\iota_{X_H}\omega=-dH$ and action $\mathcal A_H(x)=\int H_t(x(t))\,dt-\int u^*\omega$. The cap is immaterial. Put $dV=\omega^n/n!$ and $\bar K=\int K\,dV/\int dV$. Fix normalized $H$ generating $\varphi$. Let $\varphi_s=\varphi\circ\varphi_{sK}^1$, $s\in[0,S]$; choose $G_s$ to run $sK$ then $H$ with smooth time reparameterizations of integral one and vanishing near joins. Its integrated mean is $s\bar K$. The iterate generator is $G_s^{(k)}(t,x)=kG_s(kt\bmod1,x)$.

For a stroboscopic cycle $x_i=\varphi_s^i(x_0)$, $0\le i<k,\ \varphi_s^k(x_0)=x_0$, the marked visits are locations **before** the kicks, and all shorter repeats are included. Define $(Z_k)$: every contractible such cycle at every $s\in[0,S]$, including zero, has $x_i\notin\operatorname{supp}K$ for every $i$. Contractibility is with respect to the concatenated path. Arbitrary intermediate-time visits of the base path are a different condition.

For nondegenerate generators the filtered complex is finite, with differential decreasing action by positive energy, and persistence is $a\mapsto HF^{<a}$; a regular window $(a,b)$ is computed by the subquotient, not by simply truncating a list of global homology classes. For degenerate generators the concise barcode and persistence module up to the usual ephemeral ambiguity are defined by stable approximation; do not assert uniquely defined groups at arbitrary action endpoints solely from a barcode. Retain actual regular continuation maps with explicit shift/homotopy data (in particular the inequality below) and pair-of-pants filtered composition with its action-shift conventions. Choices of homotopies/perturbations are part of chain-level data; the well-defined equivalence is filtered homotopy, not a new canonical strict functor at every degenerate endpoint.

## 2. Spectrum, barcode, and selectors

**Theorem.** Under $(Z_k)$, contractible fixed-point sets are independent of $s$, and unnormalized capped actions and degreewise concise barcodes are constant. In the normalized convention
$$
 \mathcal B_j((G_s^{(k)})^0)=\mathcal B_j((G_0^{(k)})^0)-ks\bar K,\qquad
 c(v,(G_s^{(k)})^0)=c(v,(G_0^{(k)})^0)-ks\bar K
$$
for every fixed nonzero homology class $v$. Translation acts on both finite endpoints and infinite births. Hence the entire shifted persistence is constant up to the ordinary persistence isomorphism (at regular levels for degenerate Hamiltonians); all lengths, $\beta,\gamma$, and length statistics are constant.

Outside support both $K,dK$ vanish, so kicks are stationary by uniqueness. Every cycle avoided by kicks is a cycle of the unperturbed map, with the identical concatenated loop; conversely the cycles at zero persist for every $s$ by the hypothesis at zero. Thus actions agree using the same caps and zero kick contribution. Normalization subtracts $ks\bar K$.

**Compact null spectrum.** For any smooth Hamiltonian $G$, the contractible fixed-point subset of $F=\varphi_G^1$ is closed in the compact fixed set since sufficiently close Hamiltonian loops are freely homotopic by a short-geodesic homotopy. Action is continuous by local cap transport. Near a contractible fixed point $x_0$, close the segment $\varphi_G^t(x)$ by a coordinate straight-line connector from $F(x)$ to $x$ for all nearby $x$. The loops and locally transported capped area depend smoothly on $x$. Define
$$
 f(x)=\int_0^1G(t,\varphi_G^t(x))\,dt-\operatorname{area}(\text{capped closed loop}).
$$
At a fixed point the connector is constant and its area variation zero; variation along the Hamiltonian segment cancels because $d\mathcal A_G[\xi]=\int\omega(\xi,X_G-\dot x)\,dt$. Every nearby contractible fixed point is critical for $f$, with critical value its action. Sard's theorem and a countable cover make the action spectrum $E$ compact and null. No nondegeneracy used.

**Fixed-spectrum barcode lemma.** Suppose $s\mapsto B_s$ is bottleneck-continuous over an interval, locally finite away from diagonal with finitely many infinite bars, and all finite endpoints belong to a single compact empty-interior set $E$. For cuts $a<b$ outside $E$, let $r_s(a,b)$ count bars born before $a$ and dying after $b$. A matching with cost less than $\min(\mathrm{dist}(a,E),\mathrm{dist}(b,E),(b-a)/2)$ cannot cross either cut or delete a spanning bar; thus $r_s$ locally constant and then constant throughout the interval. For $a_1<a_2<b_1<b_2$ outside $E$, the number born in $(a_1,a_2)$ and dying in $(b_1,b_2)$ is
$$
 r(a_2,b_1)-r(a_1,b_1)-r(a_2,b_2)+r(a_1,b_2).
$$
Dense cuts and local finiteness recover every positive-length interval by shrinking rectangles. Counts of infinite bars use $b>\max E$ and vary $a$. Therefore barcodes identical. This also specifies the rank-invariant meaning of the claim.

[Usher–Zhang stability](https://arxiv.org/pdf/1502.07928), Cor. 1.5 and 12.2, gives bottleneck continuity from the integral uniform Hamiltonian norm. The concise barcode of a degenerate Hamiltonian is the stable extension from nondegenerate approximations: every positive-length endpoint belongs to its action spectrum, by matching endpoints under $C^2$-approximations and compactness of convergent fixed initial points with locally transported caps. The lemma applies degreewise to the common unnormalized spectrum. Fixed-class selectors are continuous and spectral, hence send the parameter interval into one connected subset of the same null set, a singleton. This finishes the theorem. If $(Z_k)$ holds for all $k$, asymptotic length-only entropy statistics are also unchanged. No independent necessity of a response has been obtained.

## 3. Actual continuation: positive energy defect and controlled reverse maps

Zero periodic visits do not mean that continuation trajectories avoid the perturbation support. On $\mathbb T^2$ let $f(x)=\eta\cos(2\pi x)$; choose nonnegative $K(x)=\epsilon\chi(x)$ supported in $(5/8,7/8)$, equal to $\epsilon$ on $[11/16,13/16]$. Choose $2\pi\eta<1/64$ and then $\epsilon$ small enough that $|f'+sK'|<1/2$, $f'+sK'>0$ on $(1/2,1)$ for $s\in[0,1]$. They Poisson commute. The kicked map is $(x,y)\mapsto(x,y+f'+sK')\bmod\mathbb Z^2$; its fixed points have $x=0,1/2$ outside the support. Thus $(Z_1)$ holds, not asserted for higher $k$.

Let $\beta(\tau)$ smooth nondecreasing, 0 for $\tau\le-1$, 1 for $\tau\ge1$, and the normalized continuation Hamiltonian $H_\tau=f+\beta(\tau)(K-\bar K)$. Its equation is $\partial_\tau u+J(\partial_tu-X_{H_\tau})=0$. There is an actual $t$-independent solution $u=(x(\tau),0)$, $x(0)=3/4,\ x'=-(f'+\beta K')$. For $|\tau|\le1$ it stays in the plateau by the speed bound $1/64$ while on the plateau (first-exit argument; distance $1/16$). It decreases in $(1/2,1)$, approaches $1$ at $-\infty$ and $1/2$ at $+\infty$ by the autonomous endpoint equations, with finite energy. Nevertheless
$$
 \int_{\mathbb R\times S^1}\partial_\tau H_\tau(u)\,d\tau dt=\epsilon-\bar K>0.
$$
Hence one cannot omit the correction in
$$
 \mathcal A_{H_+}(x_+)-\mathcal A_{H_-}(x_-)
 =-E(u)+\int\partial_\tau H_\tau(t,u)\,d\tau dt.
$$
The same example times a fixed auxiliary symplectic torus gives an actual higher-dimensional solution with support the strip times the auxiliary torus. This is not an assertion that the trajectory contributes to an isolated regular index-zero continuation map or that its net action increases.

In fact a strong **positive reverse-map** result is already present in [Çineli–Seyfaddini 2210.00771v2](https://arxiv.org/html/2210.00771v2), Lemma 6/Claim 7. For nondegenerate common contractible orbits avoiding the nonnegative perturbation, take the decreasing unnormalized homotopy. In our fixed-$k$ concatenated setting the Hamiltonians coincide near each common orbit; the homotopy correction is nonpositive. Energy identity shows that a nonconstant continuation trajectory strictly drops action. The constant continuation at each common orbit has zero energy and is regular with appropriate fixed local data. Thus the reverse continuation is triangular with unit diagonal (orientations over $\mathbb F_2$), and strictly lower-action off-diagonal entries; it is a filtered chain isomorphism, with filtered inverse by finite nilpotent triangular inversion. This is a standard argument, not a new priority theorem. In particular formal deletion-diagram examples cannot be asserted to arise from these zero-visit maps. The nonmonotone/positive direction still requires action estimates; barcode equality alone gives no canonical chain-level map in degenerate windows.

## 4. Finite-horizon quantitative obstruction: recurrence *forces closing*, not vice versa

The direct comparator [Çineli–Seyfaddini, Theorem 9 and Theorem 1](https://arxiv.org/html/2210.00771v2), published 2024 and surveyed in [Irie's ICM 2026 §7, Theorem 7.11](https://arxiv.org/html/2512.05523v1), establishes strong closing for spectrally recurrent Hamiltonian maps. The following finite-horizon consequence of the action argument makes the obstruction explicit.

Fix $K\ge0,\ s>0$. If $(Z_k)$ holds over $[0,s]$ for a single fixed $k$, then
$$
                      c_{\rm un}([M],sK)\le\gamma(\varphi^k).
$$
Indeed write $\varphi_s=\kappa\varphi$ with $\kappa=\varphi\varphi_{sK}^1\varphi^{-1}$ generated by $sK\circ\varphi^{-1}$. The iterated composition is $(\kappa\varphi\kappa\varphi^{-1}\cdots\varphi^{k-1}\kappa\varphi^{-(k-1)})\varphi^k$. On the universal cover use the concatenation $P$ of the $k$ nonnegative conjugate kicks, then the path generating $\varphi^k$ in the correct composition order. Moving the base paths through the kicks is the group-path conjugation identity up to fixed-endpoint homotopy; the integrated means agree. By spectrality and the fixed-spectrum theorem the unnormalized fundamental selector of the iterated perturbed path equals that of the base $F$. Compose with the inverse base path $\bar F$, cancel it by homotopy, and use the spectral triangle inequality to get $c(P)\le c(F)+c(\bar F)=\gamma(F)$. Compress one conjugate kick into its own time slot and set the generator zero in all others. It is pointwise at most $P$ as every other kick is nonnegative, so monotonicity, reparametrization and conjugation give $c(sK)\le c(P)$. This proves the estimate for the compatible normalized-path spectral norm (the aspherical spectral norm descends).

For nonzero nonnegative $K$, $c(sK)>0$: take a sufficiently small smooth nonconstant positive bump under $sK$ whose time-one flow is nonidentity. Its inverse Hamiltonian is nonpositive; if $c(sK)\le0$, monotonicity would make the sum of its two selectors nonpositive, contradicting nondegeneracy of spectral norm. Thus if any iterate's norm is below this positive threshold, $(Z_k)$ fails along the parameter segment; if no orbit initially visits, a supported perturbation creates one. This just recovers a finite-horizon version of the established recurrence-to-closing mechanism, not a new independent pillar. Failure of all such supported closing responses would imply a *positive* lower norm bound, not a contradiction. It is mathematically incorrect to infer nonrecurrence from the same small-norm closing argument without an independent exclusion theorem.

## 5. Firewall

[Buhovsky–Humilière–Seyfaddini 1808.09790](https://arxiv.org/pdf/1808.09790), proof of Thm 1.4, already use unchanged unnormalized action spectrum to get constant selectors. Our barcode and exact iteration bookkeeping are explicit extensions. [Usher–Zhang](https://arxiv.org/abs/1502.07928) supply stability and classification, not equality of verbose zero-length data. No arbitrary noncontractible class, spherical dense period group, or global sheaf–Floer equivalence is assumed. The verifier checks endpoint rank reconstruction and normalization arithmetic, not geometric analysis proofs.
