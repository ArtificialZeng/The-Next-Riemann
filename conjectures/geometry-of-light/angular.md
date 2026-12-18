# How long can the angular equality profile persist?

**Local proposition, 18 December 2026.** In a regular spherical polar patch, a gas confined to a narrow band around the direction that saturates the [transverse estimate](interior.md) cannot keep that profile on an arbitrarily long backward light cone. The bound below is uniform in the density and in the minimum of $F$. The clock and the entire-support hypothesis matter.

## 1. What the discarded square measures

Use $D,J,P,U,V,W,F,s$ as in [the currents](transport.md). Push the local energy measure, including the factor $4\pi r^2$, onto the radial direction cosine $z$ of future-directed photons in the polar frame. Denote it by $d\eta(z)$. Then

$$
(D,J,P)=\int _ {-1}^1(1,z,z^2)\thinspace d\eta(z).
$$

For a ray of cosine $u$ introduce the angle variable $c=(1-u)/(F(1+u))$ and its inverse $u(c,F)=(1-cF)/(1+cF)$. Put $c _ {\ast}=3/2$ and $L(z)=1-z-c _ {\ast}F(1+z)$. The remainder in the transverse estimate is exactly

$$
R=\frac VF-3W+\frac94 FU
  =\frac1F\int L(z)^2\thinspace d\eta(z).
$$

The polynomial formula includes the ingoing radial endpoint $z=-1$. For example, the contribution to $U$ from $|c(z,F)-c _ {\ast}|\ge h$ is at most $R/(Fh^2)$ for every $h>0$. More directly

$$
\int (z-u(c _ {\ast},F))^2\thinspace d\eta(z)=\frac{FR}{(1+c _ {\ast}F)^2}.
$$

Thus positive density and exact equality require a single cosine. A smooth distribution cannot concentrate positive energy on a set of zero angular measure. One can still ask about a limit of narrow beams.

## 2. The evolution of the preferred direction

Work at $r>0$ and $0<F\le1$ with $s=e^\mu\sqrt F>0$. Along a photon define $d\tau=(s/r)\thinspace dt$ and use a dot for $d/d\tau$ in this note. The [polar equations and energy law](dynamic.md) give

$$
\dot{\log r}=u,\qquad
\dot u=\frac{1-u^2}{F}\left(\frac{3F-1}{2}-P+Ju\right),\qquad
\dot F=u(1-F)+2(J-uD).
$$

Indeed the first equation is the radial velocity. The second follows by differentiating the conserved angular momentum $rE _ {\rm photon}\sqrt{1-u^2}$ and using the energy law, with the geodesic vector field continuous through $u=0$. The last follows from the two mass equations. For $-1<u<1$,

$$
\boxed{\displaystyle
\dot{\log c}=\frac{2}{1+cF}
  \left[c(1-2F)-1+\frac VF-cW\right].}
$$

The interaction has a sign at extrema. When the support avoids $z=-1$,

$$
\frac VF-cW=\int(1-z^2)\big(c(z,F)-c\big)\thinspace d\eta(z).
$$

At the largest occupied $c$ this is nonpositive, and at the smallest it is nonnegative, regardless of the density.

Even an idealized beam with a single occupied cosine cannot realize $c=c _ {\ast}$ along a nontrivial characteristic segment if all matter encountered has this same profile. Both interactions $V/F-cW$ and $J-uD$ then vanish. Zero angular drift requires $F=1/6$. At that value $u=3/5$ and $\dot F=1/2$, a contradiction.

## 3. A bound without any density ceiling

Let $K$ be a compact truncated backward radial light cone from one occupied event at time $t_1$ down to $t_0$. The full cone in the radial quotient must lie in a smooth chart with $r>0$ and $0<F\le1$. Every past-directed causal radial projection from a point in $K$ stays in $K$ until $t_0$. Use a transported gas with closed phase support compact over this patch, away from zero momentum. Assume that **every support direction in the whole cone**, including its sides, satisfies

$$
c _ -=149/100\le c\le151/100=c _ +.
$$

Vacuum subregions are allowed. Define a common clock

$$
\lambda(t)=\int _ {t_0}^t\min _ {r\in K _ {t'}}\frac{s(t',r)}{r}\thinspace dt',
\qquad K _ {t'}=\lbrace r:(t',r)\in K\rbrace .
$$

It is invariant under increasing reparametrizations of polar time. The claim is

$$
\boxed{\displaystyle \lambda(t_1)
 \le\frac{651}{1396}+15\log\frac{151}{149}
 <\frac{7}{10}.}
$$

**First move the entire cone away from small $F$.** Through any point trace back the comparison curve $dr/dt=s\thinspace b(F)$, with $b(F)=u(c _ +,F)$. It is causal and may cross vacuum. Everywhere $J-bD\ge0$ because all occupied cosines are at least $b$. With the curve's own $d\tau=(s/r)dt$, the mass equations give

$$
\frac{dF}{d\tau}=b(1-F)+2(J-bD)
 \ge \frac{349}{651}\frac45=\frac{1396}{3255}
 \quad\text{when } F\le1/5.
$$

The curve cannot cross $F=1/5$ downwards in forward time. As $F(t_0)>0$ and $d\tau\ge d\lambda$, every point with $\lambda\ge 651/1396$ has $F\ge1/5$. The comparison uses no derivatives of the gas.

**Then lower the largest occupied angle variable.** Throughout the remaining cone, at a spatial point where a photon has the largest occupied $c$,

$$
\dot{\log c}
\le\frac{2}{1+cF}\left(c(1-2F)-1\right)
\le-\frac{47}{500}\frac{200}{251}<-\frac1{15}.
$$

Here $c(1-2F)\le(151/100)(3/5)$ even if $1-2F$ is negative. Put $\lambda_0=651/1396$. For $\lambda\ge\lambda_0$ every support point satisfies

$$
c\le c _ +\exp(-(\lambda-\lambda_0)/15).
$$

To see this, raise the right side initially by a factor $1+\varepsilon$. At a first contact the support point is a maximum at its position. Its characteristic has stayed in the cone and on the support when traced backwards. The left derivative of the log ratio at contact is nonnegative, whereas the evolution makes it strictly negative because $d\tau/dt\ge d\lambda/dt$. Compactness ensures a first contact if the bound fails. Let $\varepsilon$ tend to zero. The top event has an occupied direction with $c\ge c _ -$, proving the bound. The rational comparison uses $\log(151/149)<2/149$.

If $F\le1/12$ throughout, a lower barrier alone gives $\lambda(t_1)\le(5/2)\log(151/149)<5/149$. At the smallest occupied $c$ the drift is at least $2(c _ -\cdot5/6-1)/(1+c _ +/12)>2/5$. Apply the same argument from below.

## 4. One ray with unrestricted surrounding directions

Here assume only that a chosen ray stays in the stated band on an interval $I$ in its own clock $\tau$. Define

$$
e_1=V/F-cW,\qquad e_2=J-uD,\qquad e=|e_1|+|e_2|.
$$

There is a complementary estimate

$$
|I|\le 15(1/5+2/149)+45\int_I e\thinspace d\tau.
$$

It permits repeated crossings of the transition region. To prove it, take $\alpha(F)=1$ below $1/8$, $-1$ above $1/5$, and linear between them. Set

$$
Q=\alpha(F)\log(c/c _ {\ast})+\min(F,1/5).
$$

Write $b_0=u(1-F)$ and $a_0=2(c(1-2F)-1)/(1+cF)$. The derivative of $Q$ with the two interactions removed is $\alpha a_0+Q_F b_0$, with the partial derivative taken at fixed $c$. It is at least $1/15$ in each of the three regions.

* Below $1/8$, $a_0\ge2(149/100\cdot3/4-1)/(1+151/800)>1/15$ and $b_0\ge0$.
* In the middle $|a_0|\le4/15$, $b_0\ge1396/3255$ and $Q_F\ge1-80/447$ because $|\log(c/c _ {\ast})|<1/149$. Thus $(1-80/447)1396/3255-4/15>1/15$.
* Above $1/5$, $Q_F=0$ and $-a_0>1/15$.

The actual derivative adds $2\alpha e_1/(1+cF)+2Q_F e_2$, bounded below by $-3e$. The Lipschitz chain rule suffices almost everywhere, including level sets of the two break points where $\dot F=0$ almost everywhere on those sets. Integrate and use the range of $Q$ to conclude.

For a bound in terms of stress alone, Cauchy–Schwarz applied to $L$ gives

$$
|e_1|\le2\sqrt{DR/F}+D|c-c _ {\ast}|,\qquad
|e_2|\le\frac{\sqrt{FDR}}{1+c _ {\ast}F}+2FD|c-c _ {\ast}|.
$$

Indeed $e_1=F^{-1}\int(1-z)L(z)d\eta+(c _ {\ast}-c)W$, and $|u_c|\le2F$. These bounds allow radial particles in the environment.

## 5. What is missing

The common clock may run slowly in regions of strong redshift. The cone estimate does not bound every individual photon's elapsed $\tau$. The one-ray estimate has an interaction integral. Small **average** $R$ on transverse slices does not imply small interaction along a ray, or confinement of the whole support in a band. Finally the [two-end question](04-rays.md) counts unoccupied test rays as well. None of these results rules out a sequence of different beams taking turns on successive scales. No optimal constants or priority claim are intended.

[Symbolic and rational checks](flux_check.py) · [record](flux_checks.txt)
