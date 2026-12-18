# Technical Audit of `proposal.md` and `trees.md`

## 1. Verified Claims (Checked Independently)

1. **Collision geometry and rates (`proposal.md` §§1–2):** For $N$ spheres of diameter $d=N^{-1/2}$ in $\mathbb T^3$, center-to-center contact occurs at radius $d$, giving cross-section $\pi d^2=\pi/N$, $\int _ {\mathbb S^2}((v-w)\cdot\omega) _ +\thinspace d\omega = \pi|v-w|$, and $\bar\nu = \int \nu\thinspace dM = 4\sqrt\pi \approx 7.0898154$.
2. **Two-copy survivor Boltzmann closure (`trees.md` §1, lines 9–14):** Exact stationarity of each marginal copy implies that if survivors have velocity density $M(v)u_t(v)$, disrupted labels in copy A and copy B each have exact marginal density $M(v)(1-u_t(v))$ without approximation. Simultaneous survivor-survivor collisions contribute $+u'u _ {\ast}'-uu _ {\ast}$, while survivor-disrupted collisions from copy A and copy B contribute $-2u(1-u _ {\ast})$ (overlap of freshly split pairs within time $O(d)$ affects at most an $O(N^{-1/2})$ fraction of disrupted trajectories), yielding $\partial_t u_t = \int[u'u _ {\ast}'+uu _ {\ast}-2u]\thinspace dK_v$, the exact backward Kolmogorov equation of tree $B$.
3. **Operator analysis (`trees.md` §2):**
   * $\Vert K\Vert _ {\mathrm{HS}}^2 = \pi^2\mathbb E|v-w|^2 = 6\pi^2 \implies \lambda \le 2\Vert K\Vert _ {\mathrm{HS}} = 2\pi\sqrt 6 \approx 15.390598$.
   * Carleman representation of $G$ and unitary conjugation to $L^2(\mathbb R^3,dy)$ give the exact kernel in lines 37–39 ($2/\sqrt{2\pi}$, exponents `-|v-y|^2/8` and `-(|v|^2-|y|^2)^2/(8|v-y|^2)`). By Schur's test, $\Vert G\Vert _ {L^2(M)\to L^2(M)} \le 16\sqrt{2\pi}<\infty$.
   * Since $-\nu$ is self-adjoint on $D(\nu)$ and $G+K$ is bounded symmetric, $L$ is self-adjoint on $D(\nu)$ by Kato–Rellich. Finite rank of $\mathbf 1 _ {[\epsilon,\infty)}(L)$ follows cleanly from Eq. (1) and compactness of $K$ alone.
   * **Rayleigh $2\times 2$ compression (lines 43–51):** Under $|R|$-tilting ($R=v-w$), $|R|^2/2\sim\chi_4^2$ while $P=(v+w)/2\sim\mathcal N(0,\tfrac12 I_3)$ independently. Note that `verify.py` (lines 31–32) only checks the eigenvalue of the hardcoded matrix, not the integrals; we verified the $(2,2)$ integral directly:

     ```math
     \mathbb E _ {\mathrm{tilted}}[(|P|^2+|R|^2/4-3)^2] - \mathbb E _ {\mathrm{tilted}}[(P\cdot R)^2] = \left(\frac32+2+\frac14\right) - 4 = -\frac14 \implies -\frac{1}{24}.
     ```

4. **Eigenfunction bounds & martingale limits (`trees.md` §§3–4):**
   * In $d=3$, $|v-y|^{-2}$ is locally integrable against $4\pi r^2\thinspace dr$, so $\Vert \tilde g(v,\cdot)\Vert _ {L^2(dy)}^2 \le 8\sqrt\pi$, giving rigorous local boundedness of $h$ on compact balls.
   * Povzner high-energy ratio $\frac{GH}{\nu H}\to \int_0^1(x^2+(1-x)^2)\thinspace dx = \frac23 < 1$ for $H(v)=1+|v|^4$ and the truncation $0\le b=(h-aH) _ +\le h\in D(\nu)$ rigorously yield $0<c_0\le h(v)\le C(1+|v|^4)$ (in fact $\liminf _ {|v|\to\infty}h(v)\ge 1$).
   * Because $M_t = e^{-\lambda t}\sum_i h(v_i(t))$ is a purely discontinuous martingale ($M^c\equiv 0$), $[M] _ \infty = \sum _ {s>0}(\Delta M_s)^2$ has expectation $\int_0^\infty e^{-2\lambda s}\langle 1,e^{sL}Q\rangle_M\thinspace ds \le \Vert Q\Vert _ 2/\lambda < \infty$.
   * The ANOVA / interaction-order equivalences in `information.md` and `duality.md` are algebraically exact.

---

## 2. Issues & Recommended Fixes in `proposal.md` and `trees.md`

### Issue A (Substantive heuristic gap): `trees.md` §1, line 16 — Why the limit has $1/c$ and not $1/c^2$

In `trees.md` line 16, the factor $1/c$ in $\Phi(e^s A_m/c)$ is motivated by starting the backward tree from *"an initially constant small changed fraction $p$"* (projecting the constant function $1$ onto $h$ gives $(e^{tL}1)(v)\sim \frac1c e^{\lambda t}h(v){}$) and then substituting $A_m$ for the forward amplitude.

**Why a referee will flag this:** In the forward tree $F$, $W_F$ weights particles by $h(v)$, not $1$. By multi-type Kesten–Stigum theory, the **unweighted** number of changed trajectories at an intermediate time $t_1$ is

$$
Z_F^{(2m)}(t_1) \sim 2A_m \frac{\langle 1,h\rangle_M}{c} e^{\lambda t_1} = \frac{2A_m}{c} e^{\lambda t_1},
$$

so the scalar fraction of disrupted labels in each gas at $t_1$ is $p(t_1) \approx \frac{A_m}{cN}e^{\lambda t_1}$, which **already contains $1/c$**. Plugging that scalar $p(t_1)$ into the constant-fraction backward formula $\Phi(p e^{\lambda t_2}/c)$ would give $\Phi(e^s A_m/c^2)$ — wrong by a factor of $c\approx 1.03585$.

**Exact 2-step fix to insert into `trees.md` §1:**
1. **Velocity-profile alignment:** Because $L$ is self-adjoint on $L^2(M)$, the Kesten–Stigum empirical velocity measure of the forward tree at $t_1\gg 1$ has Radon–Nikodym density w.r.t. $M$ aligned with $h(w)$, not $1$:

   ```math
   \frac{1}{N}\sum _ {j=1}^{Z_F^{(2m)}(t_1)} \delta _ {v_j(t_1)}(dw) \sim \frac{2A_m}{cN} e^{\lambda t_1} h(w)\thinspace M(dw).
   ```

   When evaluated on the leaves of the backward tree $B$ over $t_2 = t_N - t_1$, the leaf weight is already $h(w)$, whose backward martingale sum is $\sum _ {k=1}^{Z_B(t_2)} h(v_k^B(t_2)) \sim e^{\lambda t_2} W_B(v)$ (since $\langle h,h\rangle_M/c = 1$, introducing **no** second $1/c$).
2. **Two-copy antisymmetric stability:** At each collision in $F$, one copy receives $(v',w')$ while the other receives $(w)$. Why do copy A and copy B share equal halves of the density above? On $(f_A - f_B)$, the generator is $L _ {\mathrm{anti}} u = \int[u(v')+u(w')-u(v)-u(w)]\thinspace dK_v = (G-K-\nu)u$. Subtracting $2\langle u,Ku\rangle_M$ from `trees.md` Eq. (1) immediately yields

   ```math
   \langle u, L _ {\mathrm{anti}} u\rangle_M = -\frac14\iint [u'+u _ {\ast}'-u-u _ {\ast}]^2\thinspace M(dv)\thinspace dK_v \le 0.
   ```

   Hence the copy-A minus copy-B velocity asymmetry cannot grow exponentially ($O(1)$ on collision invariants, decaying elsewhere) and is $O(e^{-\lambda t_1})$ relative to the symmetric $e^{\lambda t_1}h$ mode.

### Issue B (Minor precision): Positivity argument in `trees.md` §2 (line 52) & domain of $v$ in `proposal.md` (line 34)

* **`trees.md` line 52:** *"The positive off-diagonal kernel of $K$ makes the Rayleigh quotient strictly increase under absolute values..."* Note that Eq. (1) **cannot** be used here because $[|u'|+|u _ {\ast}'|-|u|-|u _ {\ast}|]^2$ can exceed $[u'+u _ {\ast}'-u-u _ {\ast}]^2$ (e.g. $u'=1,u _ {\ast}'=-1,u=u _ {\ast}=0$). State explicitly that $\langle |u|,L|u|\rangle_M > \langle u,Lu\rangle_M$ uses $L = G + K - \nu$ together with **both** the positivity of Carleman's kernel for $G$ (lines 37–39) and the strict positivity of the kernel of $K$ (while $u\in D(\nu^{1/2})\iff |u|\in D(\nu^{1/2})$ holds automatically for a multiplication form domain).
* **`proposal.md` line 34:** `trees.md` §4 proves $L^2$ convergence of $e^{-\lambda t}\sum_j h(v_j(t))$ under initial law $M$, which defines $W_F(v), W_B(v)$ for **$M$-almost every $v$** (note that the one-step density $g_1(v,\cdot)/m$ is not in $L^2(M)$ for fixed $v$). Either add *"for $M$-almost every $v$"* in `proposal.md` line 34, or note that Povzner's negative drift $L(1+|v|^{10})\le C _ {10}(1+|v|^{10})$ gives pointwise $L^2$ convergence for all $v\in\mathbb R^3$.

---

## 3. Explaining the Finite $N$ Simulation Discrepancies (`statistics.txt`, `contrast.txt`, `precision.txt`)

### A. Spatial localization on $\mathbb T^3$ + Jensen's inequality on $\Phi$
In `proposal.md`, the torus has unit side length while $d=N^{-1/2}$, fixing the mean free path at $l _ {\mathrm{mfp}}=(\sqrt 2\pi)^{-1}\approx 0.225$ and mean free time at $\tau _ {\mathrm{mfp}}=(4\sqrt\pi)^{-1}\approx 0.141$.
* On $\mathbb T^3\times\mathbb R^3$, the spatial forward generator is $\mathcal L _ {\mathrm{sp}} = -v\cdot\nabla_x + L$. On spatial Fourier modes $k\in\mathbb Z^3\setminus\lbrace 0\rbrace$, $L_k = -2\pi i(k\cdot v)+L$ satisfies $\mathrm{Re}\langle \hat f,L_k\hat f\rangle_M \le \lambda\Vert \hat f\Vert ^2$ with strict inequality (since $k\cdot v$ is nonconstant on $h$), so $\lambda_1 = \sup _ {k\ne 0}\mathrm{Re}\sigma(L_k) < \lambda$. However, at $|k|=1$, $\lambda - \lambda_1 \approx 1.8 \ll \lambda \approx 14.73$, so spatial non-uniformity decays slowly as $e^{-(\lambda-\lambda_1)t_N} \asymp N^{-(1-\lambda_1/\lambda)} \approx N^{-0.12}$.
* Crucially, $\Phi(z)=\mathbb E[e^{-zW_B}]$ is **strictly convex** ($\Phi''(z)>0$). Whenever the local disrupted amplitude $Z(x,t)$ varies across $x\in\mathbb T^3$ around its spatial mean $\bar Z(t)$,

  ```math
  \int _ {\mathbb T^3} \Phi(Z(x,t))\thinspace dx \ > \ \Phi(\bar Z(t))
  ```

  by Jensen's inequality. Thus spatial localization **always biases finite $N$ survival upward**, delaying $T _ {50}$ (`1.20` vs `0.72` at $m=1$; `0.369` vs `0.086` at $m=128$, where $T _ {50}\approx 0.354$ is only $2.5$ mean free times and $m/\sqrt N=1$ sits directly on the critical tube-overlap scale of `first-hit.md`) and stretching $T _ {20}-T _ {80}$.
* **Finite-size scaling confirms convergence rather than failure:** In `contrast.txt`, the excess over `0.03878` at $N=1024, 4096, 16384$ is `0.02552 -> 0.01750 -> 0.01121` (shrinking by $\sim 33\%$ per quadrupling of $N$, i.e. $\sim N^{-0.30}$), extrapolating cleanly to `0.0388 ± 0.002`.
* **Recommended 3-way control experiment:** Run a **spatially localized Bird DSMC / stochastic Kac gas on $\mathbb T^3$** with the exact two-copy collision rule alongside (a) deterministic hard spheres and (c) a globally well-mixed two-copy Kac gas. Comparing `(a) - (b)` vs `(b) - (c)` cleanly separates deterministic recollision/excluded-volume effects from $\mathbb T^3$ spatial homogenization without needing $N=10^7$.

### B. Why `precision.txt` breaks earlier as $N$ grows (and a route to an A-tier upgrade!)
In Boltzmann–Grad scaling $d=N^{-1/2}$, an angular velocity error $\delta\theta$ produces impact-parameter offset $l _ {\mathrm{mfp}}\delta\theta$, magnifying outgoing angle error by $\sim l _ {\mathrm{mfp}}/d \asymp \sqrt N$ per collision (Krylov–Sinai pinball effect). Hence the classical Lyapunov exponent **diverges** with $N$:

$$
\lambda _ {\mathrm{Lya}}(N) \asymp \frac12\bar\nu \log N.
$$

Consequently, 53-bit roundoff ($2^{-53}$) reaches $O(1)$ collision-order divergence in time $\Theta(1/\log N)$ (`0.99 -> 0.64 -> 0.41 -> 0.27` in `precision.txt`), crossing below $T _ {50}(N)\asymp \lambda^{-1}\log N$.

**High-leverage conceptual upgrade for Candidate 08:**
Replace zero-tolerance trajectory identity (which breaks trivially for any smooth potential) by macroscopic velocity decorrelation $\frac1N\sum _ {i=1}^N \mathbf 1\lbrace |v_i^A(t)-v_i^B(t)|>\delta_0\rbrace$ across short-range potentials $V(r/d)$ ($d=N^{-1/2}$) sharing the **same Boltzmann equation on fixed intervals $[0,T]$**:
1. **Compactly supported (or super-exponential) potentials:** Pinball amplification cannot jump across empty space, so redrawing one velocity scrambles the gas at $t _ {\ast} \sim \frac{\log N}{\lambda(V)}$ via the two-tree law of `08`.
2. **Power-law short-range potentials $V(r/d)=(d/r)^s$ ($s>3$, e.g. $r^{-12}$):** Redrawing one velocity exerts an immediate $O(d^s)=O(N^{-s/2})$ force change at distance $\Theta(1)$, which pinball chaos ($\lambda _ {\mathrm{Lya}}\asymp \frac12\bar\nu _ {\mathrm{eff}}\log N$) amplifies by $(\sqrt N)^k$ over $k$ collisions to reach $O(1)$ scrambling in **bounded macroscopic time $t _ {\ast} \asymp C(s) = \Theta(1)$**!

Framing `08` around **when and why macroscopic scrambling breaks Boltzmann kinetic equivalence** ($t _ {\ast}=\Theta(\log N)$ vs $t _ {\ast}=\Theta(1)$ across potentials with identical finite-time Boltzmann limits, right beyond the Deng–Hani–Ma 2025 finite $T$ horizon) elevates `08` from a single-model calculation to a genuine structural dichotomy in mathematical physics.
