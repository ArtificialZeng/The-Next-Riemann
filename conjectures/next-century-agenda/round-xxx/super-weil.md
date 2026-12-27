# The complexity-filtered super-Weil problem: actual exponential cancellation

This manuscript isolates an unconditional geometric fact that is stronger than observing that a termwise application of the Weil upper bound is too weak. The signed circuit–cohomology transform of Round XXIX really does contain an enormous amount of absolute mass for a simple explicit circuit, for **every** marked configuration in the long-output regime. CFDA asks for further cancellation of that actual mass. The underlying Boolean Fourier example is the classical quadratic bent function; no originality is claimed for bent functions themselves.

## 1. Explicit short classical and interference circuits

For even $N=2m$, set
$$
B_N(y)=(-1)^{\sum_{j=1}^m y_{2j-1}y_{2j}},
\quad h_C(y)=\frac{1-B_N(y)}2 .
$$
A classical circuit computes the $m$ ANDs and their XOR using $O(N)$ gates. With normalized Walsh coefficients, the two-bit sign $(-1)^{ab}$ has coefficient $2^{-1}(-1)^{uv}$ at $(u,v)\in\{0,1\}^2$: sum first over $b$ and only $a=v$ survives. Independence of the pairs gives exactly
$$
\widehat B_N(S)=2^{-N/2}(-1)^{\sum_{j=1}^m 1_{2j-1\in S}1_{2j\in S}}.
$$
In particular all $2^N$ coefficients have equal magnitude $2^{-N/2}$. The nonconstant Fourier mass of the acceptance function is
$$
\sum_{S\ne\varnothing}|\widehat h_C(S)|
=(2^N-1)2^{-N/2-1}.
$$

There is a genuinely probabilistic quantum acceptance function with the same spectral structure. Prepare a control qubit in $|+\rangle$. For each pair of input bits apply CCZ to the control and that pair, using the exact Clifford+T construction from Round XXIX (or compute each AND into a clean ancilla, controlled-Z to the control, uncompute). On a fixed basis input the accumulated relative phase is $B_N(y)$. Apply $T=\operatorname{diag}(1,e^{i\pi/4})$ to the control, then $H$, then a computational-basis measurement, accepting 1. Its acceptance probability is
$$
h_Q(y)=\frac12-\frac{B_N(y)}{2\sqrt2}.
$$
This takes $O(N)$ Clifford+T gates and $O(N)$ or fewer clean ancillas, and
$$
\sum_{S\ne\varnothing}|\widehat h_Q(S)|
=(2^N-1)2^{-N/2}/(2\sqrt2).
$$
All amplitudes are exact. These are allowed observations for $N\le B_d$ and sufficiently large $d$. For odd $N$, ignore one bit (the formulas hold with $N-1$ and the zero Fourier coefficients on the unused bit). On the slice of even $N\asymp2^{\sqrt d}$, the mass is $2^{\Omega(2^{\sqrt d})}$. This is doubly exponential in $\sqrt d$, not in $d$ itself.

## 2. Absolute mass lower bound for the actual cohomology

For any configuration in the core, put $Q=q+1-N$, and $b_S=\widehat\mu_A(S)$. Let
$$
B=\frac{2(N-1)\sqrt q}{Q}.
$$
The individual Weil estimates from XXIX imply $|b_S|\le B$ for every $S\ne\varnothing$ ($N\ge2$). The source is supported on at most $Q$ words, so by Cauchy–Schwarz
$$
\sum_y\mu_A(y)^2\ge 1/Q .
$$
Walsh Parseval, with the normalization in XXIX, gives
$$
\sum_{S\ne\varnothing}|b_S|^2
=2^N\sum_y\mu_A(y)^2-1\ge 2^N/Q-1.
$$
Because $|b_S|^2\le B|b_S|$, it follows that
$$
\boxed{\sum_{S\ne\varnothing}|b_S|\ge\frac{2^N/Q-1}{B}.}
$$
This is useful in the regime $2^N>Q$; for small $N$ we simply use the trivial nonnegative lower bound.

Use either explicit circuit above, and let $\kappa=1/2$ for the classical one and $\kappa=1/(2\sqrt2)$ for the quantum one. Since every nontrivial Walsh coefficient of its acceptance function has magnitude $\kappa2^{-N/2}$, the **actual** termwise absolute contribution to the signed current is
$$
\begin{aligned}
A_A(h)&=Q^{-1}\sum_{S\ne\varnothing}
|\widehat h(S)|\,|\operatorname{Tr}(F_q\mid W_S)|\\
&=\sum_{S\ne\varnothing}|\widehat h(S)b_S|\\
&\ge\kappa2^{-N/2}\frac{2^N/Q-1}{2(N-1)\sqrt q/Q}\\
&=\boxed{\frac{\kappa(2^{N/2}-Q2^{-N/2})}{2(N-1)\sqrt q}}.
\end{aligned}
$$
For $N\ge d+2$, $Q\le2^{d+1}$ and $Q/2^N\le1/2$. Therefore
$$
A_A(h)\ge\frac{\kappa\,2^{N/2}}{4(N-1)\sqrt q}.
$$
In particular for even $N\asymp2^{\sqrt d}$, on **every** such marked configuration the actual normalized absolute Frobenius mass is at least
$$
2^{N/2-d/2-\log_2 N-O(1)}
=2^{\Omega(2^{\sqrt d})}.
$$

On the other hand $h:[0,1]$ is a bounded acceptance probability, so already unconditionally the actual signed discrepancy satisfies $|\langle\mu_A-U_N,h\rangle|\le1$. Thus enormous cancellation between actual signed traces is forced by positivity, not just by loose Weil upper bounds; the infinity and deleted-pole terms are included in $W_S$ throughout. This proof assumes neither CFDA nor independence of the $b_S$. In particular the full Fourier spectrum cannot all be tiny enough to make absolute summation work, given the low support of $\mu_A$.

Under CFDA, the signed discrepancy must in addition be at most $\epsilon_d=2^{-d^{1/4}}$. Relative to the absolute mass, this would require a signed-to-absolute ratio at most
$$
\frac{4(N-1)\sqrt q}{\kappa 2^{N/2}}\cdot 2^{-d^{1/4}}.
$$
The cohomological statement has a genuine nontrivial cancellation problem even for these short circuits. This is **not** an unconditional proof of the required tiny discrepancy: the trivial bound one and the forced cancellation ratio versus enormous absolute mass cannot be iterated to yield a decaying bound.

## 3. Exact equivalence and scope

With the original $W_S$ (or the canonical compactly supported complex of functor.md), CFDA is exactly the following uniform complexity-filtered super-Weil principle:
$$
\sup_{h\in\mathcal E_{N,S_d}}
\left|\sum_{\varnothing\ne S\subseteq[N]}
\widehat h(S)\operatorname{Tr}(F_q\mid W_S)\right|
\le Q\,\epsilon_d ,
$$
for every marked configuration in the admissible scales. One direction is Fourier inversion, the other applies the same exact identity in reverse. No separate unproved cohomology or circuit premise is hidden. For an arbitrary bounded function, including the range indicator, this inequality need not hold; the circuit filtration is essential.

The corresponding $2^N-1$ geometric-character complexes are linked through tensor product of local systems and the common punctured field line; one must not pretend that all $2^N$ arbitrary Frobenius spectra can be chosen independently, or that cohomology tensor products are automatically multiplicative. Termwise Deligne/Weil estimates alone give a bound of order $B 2^{N/2}$ for these tests, and §2 proves that even replacing them by exact magnitudes of traces cannot give a small discrepancy bound by absolute summation. The difficulty is cancellation across the *common* configuration and the circuit's signed coefficient function.

This is a geometry-specific reformulation plus a new absolute-mass obstruction. It is not a second logically independent complexity conjecture or a proof that generic PRG security logically fails to imply CFDA. Generic sparse PRGs also obey Parseval and the bent-function absolute-mass obstruction on their own Fourier spectra; what is specific here is that the mass is realized by a typed family of Frobenius cohomologies attached to **each** allowed geometric configuration. The actual signs and simultaneous circuit-weighted cancellations remain the target.
