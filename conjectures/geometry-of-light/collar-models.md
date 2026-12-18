# Two checks on the one-cone hypotheses

These examples test the assumptions in [the one-cone argument](collar.md). The second is a local metric construction. It makes no assertion about solving the global Einstein–Vlasov equations.

## A flat diamond

Use $t=v+u/2$ and $r=v-u/2$ in Minkowski space. The diamond has tips at times zero and two at the spatial origin. Its waist has area $4\pi$. The metric is

$$
-2\thinspace du\thinspace dv+(v-u/2)^2 q_0
$$

for the unit round metric $q_0$. The lower cone is $u=0$ and the upper one is $v=1$. Take $0<v\le1$ and $0\le u/v\le1/2$. In the notation of the [hypotheses](collar.md), $H=\beta=0$, $j=v$, $g=1$, $\sigma=0$ and $d=u/v$. The two eigenvalues of $vS$ are $1/(1-d/2)$. The norm of $\gamma^{-1}\partial_u\gamma$ is at most $4/(3v)$. Both tests hold. The integrated area in (2) is $4\pi/3$.

## An explicit local family with shear

Let $T$ be a smooth self-adjoint trace-free endomorphism on the round sphere, with eigenvalues $\pm\tau(x)$ and $0\le\tau\le1$, nonzero somewhere. For example take the trace-free part of the endomorphism $w\mapsto\langle w,\nabla x_3\rangle\nabla x_3$. Choose a nonzero smooth $f$ supported inside $(1/3,2/3)$ with $|f'|\le 1/4$. Fix a smooth cutoff $0\le h\le1$ supported in $(1/4,3/4)$ and equal to one on $[1/3,2/3]$. For $0\le s\le1$ set

$$
b(v)=v-\frac{s^2}{4}\int_0^v(v-z)h(z)\thinspace dz,\qquad
a(v)=b(v)/b(1),\qquad q_v=q_0(\exp(2sf(v)T)\thinspace\cdot,\cdot).
$$

Thus $3/4\le b'\le1$, $3v/4\le b\le v$, and $\det q_v=\det q_0$. In the collar take

$$
d\ell^2=-2\thinspace du\thinspace dv+R^2q_v,\qquad R=a(v)-u/(2a'(v)).
$$

Here $s$ labels the metric. Both end neighborhoods are flat because $a$ is affine and $q_v=q_0$ there. Indeed the linear null coordinates $a(v)$ and $u/a'$ give the first metric locally. Near $v=1$ the remaining affine distance in $u$ to the upper tip is $2a'(1)\ge3/2$.

On the lower cone $j=a$, $g=va'/a\in[3/4,1]$ and the shear magnitude is $v|sf'|\tau$. The Ricci component on its generators is

$$
\mathrm{Ric} _ {vv}=-2a''/a-2s^2(f')^2\tau^2\ge0.
$$

On the support of $f'$ use $-a''/a=s^2/(4b)\ge s^2/4$. Elsewhere the conclusion follows by concavity. This check is only for the specified cone component.

For $d=vu/a^2\le1/4$ we have $R/a=1-d/(2g)\ge5/6$. The shift and scalar metric coefficient vanish. The screen gradients of $g$ and $j$ vanish too. The operator norm of the $u$ derivative relative to the screen metric is $1/(a'R)\le C v/a^2$. Also

$$
vS=vR_v I/R+v s f' T,\qquad
vR_v/R-g=\frac{vu}{2R}\left(\frac{a''}{(a')^2}+\frac1a\right).
$$

The right-hand side is bounded in magnitude by $C d$, uniformly over the family. This verifies (1) of the one-cone argument with common constants. Since $v\le a\le 4v/3$, the integral in (2) is at most $(4/3)^{11/2}4\pi/3$. The expansion test holds as well. For $s>0$ the shear is nonzero on part of the cone.

The example demonstrates that the collar estimates allow anisotropic screens. It controls neither global scattering nor the matter tensor away from the cone. The unsolved part of 04 includes deriving a useful geometric condition from its actual hypotheses.

[Algebraic checks](propagation_check.py) · [Recorded output](propagation_checks.txt)
