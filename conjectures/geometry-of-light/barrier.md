# Why a pressure certificate of this form cannot finish the problem

**Method obstruction.** Let $0<\delta\le1/12$. No choice of $4<p<11/2$, positive differentiable weight $h(F)\le1$ and differentiable nonnegative boundary term $q(F,b)$ makes the [coupled pointwise argument](coupled.md) work on the full algebraic domain below. Even unrestricted polynomial degree cannot remove this obstruction. It does **not** rule out estimates using additional field equations, the history of the gas, or restrictions on which interior states can occur.

## Specify the method being tested

Use the notation of [the proof](coupled.md). The domain consists of

$$
\delta\le F\le1,\quad 0<b\le1,\quad H,K,P\ge0,\quad HK\ge P^2.
$$

The method requires the following inequality at every such tuple:

$$
B-(p+2H)q-q_F\dot F-q_b\dot b\ge0 ,
$$

where, for $\chi=1-F$,

$$
B=(p-4)Fh+\frac{2(3F-1)b}{p+1}
+h'(F)[F(\chi-P)-K],\quad
\dot F=\chi-P-FH,\qquad
\dot b=(p+1)(h-b)-Hb .
$$

Dots denote transverse logarithmic radial derivatives. This is precisely the remaining integrand after subtracting the derivative of $r^pY^2q$. All tests for the five-term certificate are of this form, using $x=\delta/F$ as a coordinate. Allowing a weight bounded above by a different positive constant changes only the normalization of $h,b,q$.

## A stationary tuple in the relaxed domain

Choose any $0<F\le1/12$ in the domain, for instance $F=1/12$. At this point take

$$
H=\frac{1-F}{2F},\qquad P=\frac{1-F}{2},\qquad K=F^2H,\qquad
b=\frac{(p+1)h}{p+1+H}.
$$

These values obey $HK=P^2$, $0<b\le1$, $\dot F=\dot b=0$ and $F(\chi-P)-K=0$. The derivative terms disappear for **every** candidate. The remaining expression is at most $B$, because $q\ge0$. Multiplying $B/h$ by the positive factor $p+1+H$ gives

$$
(p-4)F(p+1+H)+2(3F-1)
=F(p^2-7p/2+4)+(p-8)/2.
$$

The right side is strictly increasing in both $p$ and $F$ in this range. At $p=11/2$ it is $15F-5/4\le0$. For every permitted $p$ it is strictly negative. The desired pointwise sign is impossible.

The strict range of $p$ is important. The overlap argument requires $p-2<7/2$ and a power at equality would lose a logarithm. This result still leaves a gap between $8/9$ and $11/12$ in compactness, without claiming that every intermediate value is accessible to the method.

## What the tuple leaves out

The equality $HK=P^2$ models degeneracy in the radial Gram matrix. For fixed $p$ the sign failure is strict, so imposing strict positivity of that determinant alone does not fix it. One may increase $K$ slightly, by continuity. But the tuple does **not** specify a smooth solution or an attainable transverse profile. In particular one cannot infer persistent support of tangentially moving radiation simply from local positivity.

A check on persistence is available. If the tuple's $F,H,P,K$ held throughout an open radial spacetime patch with constant $F$, in a polar chart the mass would be $M=\chi r/2$. Since $M$ is independent of time the polar flux is zero. The tuple saturates the Gram determinant, so the radial pressure vanishes in that frame (the density is positive). Trace zero gives $2p_T=\rho$. Stress conservation with zero flux throughout the patch then requires $\rho\thinspace r\mu_r=2p_T$ for the polar lapse $e^\mu$. The polar equation gives $r\mu_r=\chi/(2F)$. Thus $\chi=2/3$, incompatible with $F\le1/12$. The zero-flux conservation equation follows directly from $\nabla_a T^a{} _ r=0$ for a diagonal tensor, even with a time-dependent lapse. See [the polar equations](dynamic.md) and [the radial balance equation](static.md).

This distinction identifies a concrete missing input. The bad tuple cannot fill an open patch exactly. Can rapid oscillations or extremely thin shells approximate it for enough logarithmic scales to spoil the **integrated** inequality? An estimate that uses momentum conservation across time would address information absent from the pointwise relaxation. The [exact algebra check](coupled_check.py) verifies the cancellation and polynomial identity only.

A [quantitative annulus estimate](duration.md) now addresses this issue for fixed spatial annuli. It requires only bounds on the flux at the two times and places no smallness assumption on pressures in between.
