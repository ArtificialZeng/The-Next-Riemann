# Choice of null weights · exploratory calculations

Take affine distance $s$ from either tip of the diamond, with tangent $k$ directed toward the waist. Use the absolute frequency $|p\cdot k|$. In a flat diamond of half-duration $R$, label a ray at time zero by position $x$ and unit direction $n$, frequency one. Its entry and exit weights $s|p\cdot k|$ are $R-n\cdot x$ and $R+n\cdot x$. Their sum is $2R$. Thus the uncorrected inverse-cube integral over $d^3x\thinspace d\Omega_n$ is $2\pi^2/3$.

## A failure of the uncorrected weight in a comparison geometry

On an annulus take $ds^2=-r^2dt^2+3dr^2+r^2d\Omega^2$. The radial stress is zero and $m=r/3$. Einstein's equations give $\rho=1/(12\pi r^2)$ and $p_t=\rho/2$. The optical spatial metric is a cylinder $dy^2+d\Omega^2$ with $y=\sqrt3\log(r/R)$. This annular idealization is singular if extended to zero. It is outside the proposed smooth scattering class.

Use the two radial null boundaries $t=\pm\sqrt3\log(R/r)$. With affine distance measured from the ideal limiting tip, $s=\sqrt3 r^2/(2E_k)$ for Killing energy magnitude $E_k$, since $|dr/ds|=E_k/(\sqrt3 r)$. For a ray of frequency one at $r_0$ on the central slice, let $v=dy/dt$ be its constant optical radial velocity. Its Killing energy is $r_0$. At the lower and upper endpoints, respectively,

$$
s|p\cdot k|=\frac{\sqrt3}{2}r_0(1\mp v).
$$

The uncorrected sum is $\sqrt3 r_0$, giving $(16\pi^2/3)\int dr_0/r_0$ for the inverse-cube integral. This divergence even occurs on $|v|\le 1/2$. Truncating the cylinder produces a long finite contribution on rays whose whole transit stays in the annulus. No construction of a regular past and future is asserted.

## A correction with a finite focusing cost

Let $j$ be the square root of the transverse area density of a bundle of generators in tip angular coordinates. Use $w=(j _ {\rm end}/j)s|p\cdot k|$. In the cylindrical model $j _ {\rm end}/j=R/r$. The two endpoint radii are $r _ \mp=R(r_0/R)^{1/(1\mp v)}$. Use the larger radius endpoint, with factor $1+|v|$. Its contribution is at least $(\sqrt3/2)R(r_0/R)^{1/2}$. The resulting inverse-cube integral converges at zero.

For a regular cone, $j(0)=0$, $j'\ge0$ and $-j''\ge4\pi T _ {kk}j$ by Raychaudhuri. The corrected weight costs at most $j _ {\rm end}^2/(4\pi)$ per unit tip solid angle because $\int_0^{s _ {\ast}}-sj''ds=j _ {\rm end}-s _ {\ast} j'(s _ {\ast})$. No lower bound on the final expansion is used.

## Normalizations for numerical reproduction

In the flat unit diamond put $z=x\cdot n$, $b^2=|x|^2-z^2$, $a _ \pm=1\pm z$. The two affine distances are $(a _ \pm^2+b^2)/(2a _ \pm)$, so

$$
W=2\sum _ \pm \frac{a _ \pm^2}{a _ \pm^2+b^2},\qquad
\mathcal I=8\pi^2\int_0^1 dz\int_0^{1-z^2}\frac{d(b^2)}{W^3}.
$$

Since $b^2\le a _ +a _ -$, one has $2\le W\le4$. The numerical result is about $3.41903$. For the ideal cylindrical calculation the corresponding integral, with $y=-\log(r_0/R)$, is

$$
\frac{128\pi^2}{3}\int_0^1dv\int_0^\infty
\frac{dy}{[(1+v)e^{y/(1+v)}+(1-v)e^{y/(1-v)}]^3}.
$$

It is about $14.3409$. Substituting $y=(1-v)t$ resolves a narrow region near $v=1$. Two coordinate choices agree to eight decimal places. A preliminary lower-accuracy nested quadrature returned about $14.340888$ and a separate attempt with an incorrect exponential normalization gave an integration warning. Neither was used as a certificate. The convergence argument above is analytic.

Run [check.py](check.py) with Python, NumPy, SciPy and SymPy. The [recorded results](checks.txt) include a symbolic check of three derivative identities in [static.md](static.md) and numerical tests of the Jacobi matrix argument in [wave.md](wave.md). The eight smooth vacuum profiles have $H(u)=a\left(\begin{smallmatrix}\cos(2\pi n u)&\sin(2\pi n u)\\ \sin(2\pi n u)&-\cos(2\pi n u)\end{smallmatrix}\right)$ with $n=0,1,3,9$. For each, $a$ is 0.5 or 0.99999 times a numerically located zero of the endpoint expansion. Both signs of expansion are sampled on the grid. The singular values, symmetry check and separate Gaussian quadrature test of reduction of order are numerical diagnostics only.
