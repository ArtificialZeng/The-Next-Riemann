# A strictly increasing rate for the first disruption

Here is a consequence of the proposed [first-hit theorem](first-hit.md). At the critical scale $m/\sqrt N\to b\in(0,\infty)$ the limiting time $m\tau$ has a strictly increasing hazard from $6\sqrt\pi$ to $8\sqrt\pi$. There is also a constant correction to the far tail. These are statements about the limiting first hit, separate from the later transition in the fraction of surviving histories.

## Where the overlap comes from

For nonparallel velocities $g,h$ set $I(x)=|D_x(g)\cap D_x(h)|$. Parameterize the newly swept volume of the first tube by $y=n+s g$ with $|n|=1$, $n\cdot g>0$ and $0<s\le x$. Its volume element is $(n\cdot g)\thinspace dn\thinspace ds$, using the first entry of the moving ball. Every point of the intersection has a later entry time into one of the two tubes. Ties have measure zero. In the first parameterization a simultaneous contact requires $2n\cdot(g-h)+s|g-h|^2=0$, one value of $s$ for each $n$.

When this later entry is in the first tube, the point already lies in the other tube by time $s$ exactly when

$$
\min _ {0\le k\le1}|n+s(g-kh)|^2\le 1
\quad\Longleftrightarrow\quad
s\le T(g,h,n)=\max _ {0\le k\le1}
\frac{2[n\cdot(kh-g)] _ +}{|g-kh|^2}.
$$

Thus, summing the two possible orders,

$$
I(x)=\sum _ {(u,v)=(g,h),(h,g)}
\int _ {\mathbb S^2}(n\cdot u) _ +\min(x,T(u,v,n))\thinspace dn .
$$

Take expectation with $(g,h)=(V-U,\widetilde V-U)$ from the first-hit note. Write $\mu$ for the resulting measure of positive $T$ weighted by the displayed flux, summing both orders. This finite measure has mass $2\sqrt\pi$ by the small $x$ calculation in that note. It has no atoms on $(0,\infty)$ and gives positive mass to every open subinterval there. Indeed decompose the six-dimensional Gaussian into radius and direction in ordinary polar coordinates. Given the direction the radius has strictly positive density everywhere on the positive half-line, the weight scales linearly with radius and a positive $T$ scales inversely. Apply this to the positive-measure set with $T>0$.

Consequently the negative log of the limiting survival probability at $a$ is

$$
H_b(a)=8\sqrt\pi\thinspace a-b\int\min(a/b,T)\thinspace\mu(dT),\qquad
H_b'(a)=8\sqrt\pi-\mu((a/b,\infty)).
$$

This proves the strict increase of the hazard and both endpoint values. The averaged rate $f(x)$ is strictly increasing too. The independent-clock model overstates the chance of a first hit at **every** finite positive time on the critical scale.

## The tail remembers one angle

Write $\theta$ for the angle between the two rays. At height $z$ perpendicular to their plane, the infinite tubes are planar rays thickened by a disk of radius $R=\sqrt{1-z^2}$. In the intersection outside the common disk, split directions at the angular bisector. In the half closer to one ray let $\varphi$ be the angle from the farther ray. For $\theta/2\le\varphi\le\pi/2$ the radius ranges from $R$ to $R/\sin\varphi$. Integrating both halves gives area

$$
R^2\int _ {\theta/2}^{\pi/2}(\csc^2\varphi-1)\thinspace d\varphi
=R^2\left(\cot(\theta/2)-(\pi-\theta)/2\right).
$$

Integrating $z$ from $-1$ to $1$ gives the factor $4/3$. The joint angular density with respect to the product of uniform directions is bounded because the Gaussian covariance is positive definite. The singularity of $\cot(\theta/2)$ is integrable against $\sin\theta\thinspace d\theta$. By symmetry of the triangle with vertices $U,V,\widetilde V$ we have $\mathbb E\theta=\pi/3$. Monotone convergence yields the finite constant

$$
C=\int T\thinspace\mu(dT)=\frac43\big(\mathbb E\cot(\theta/2)-\pi/3\big).
$$

It follows that $H_b(a)=8\sqrt\pi\thinspace a-bC+o(1)$ as $a\to\infty$ with $b$ fixed. The tail follows the larger asymptotic rate, yet the survival ratio relative to the faster exponential tends to $e^{bC}$.

For a numerical evaluation, normalize both Gaussian vectors to coordinate variance one. Their coordinate correlation is $\rho=1/2$. Conditional on the first vector, the component of the second along the first has mean $\rho$ times the first length, independently of the perpendicular length, whose law is $\sqrt{1-\rho^2}\chi_2$. Hence $\mathbb E\cot\theta=2\rho/\sqrt{1-\rho^2}$. To compute $\mathbb E\csc\theta$, scale the two lengths by dividing by $\sqrt{1-\rho^2}$. Relative to independent standard three-dimensional Gaussians, the new density factor is $(1-\rho^2)^{3/2}\exp(\rho r s\cos\theta)$ for scaled lengths $r,s$. Average over opposite directions to expand the hyperbolic cosine with nonnegative terms. Use $\mathbb E r^{2j}=2^j(3/2) _ j$ under the independent reference and the angular integral $\frac12\int_0^\pi\cos^{2j}\theta\thinspace d\theta=\frac{\pi}{2}\binom{2j}{j}4^{-j}$. This gives

$$
\mathbb E\csc\theta=\frac{\pi}{2}(1-\rho^2)^{3/2}
\sum _ {j\ge0}\frac{(3/2) _ j^2}{(j!)^2}\rho^{2j}.
$$

Here the parentheses denote rising factorials. Since $\cot(\theta/2)=\csc\theta+\cot\theta$, the two terms give $C\approx 2.7154122$. The [checks](verify.py) compare the series with a separate integral over the two planar angles and the [tube simulation](tube.txt) estimates the averaged rate directly.
