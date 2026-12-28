# Exact arithmetic quaternion axis atlas

Two actual cocompact norm-one lattices furnish intersection, equal-length multiplicity, and nonreal complex-distance tests. Classical arithmetic lattice existence and compactness are credited; the explicit calculations are exact.

## 1. Division algebras and closed quotients

For base \(F\) write \(B=(a,b)_F\) with basis \(1,I,J,K=IJ\), \(I^2=a,J^2=b,IJ=-JI\). Reduced norm and trace
\[
N(x)=x_0^2-a x_1^2-b x_2^2+ab x_3^2,\quad {\rm Tr}(x)=2x_0.
\]
The real/complex embedding sends x to
\[
\begin{pmatrix}
x_0+\sqrt a x_1&\sqrt b(x_2+\sqrt a x_3)\\
\sqrt b(x_2-\sqrt a x_3)&x_0-\sqrt a x_1
\end{pmatrix}.
\tag{1}
\]
For R take \(F=\mathbb Q,\ a=2,b=3\), order \(\mathbb Z[1,I,J,K]\). Division follows by infinite descent: primitive integer norm-zero tuple mod3 gives \(x_0^2-2x_1^2=0\) and therefore \(3\mid x_0,x_1\); divide by 3 and similarly conclude \(3\mid x_2,x_3\), contradiction. For C take \(F=\mathbb Q(i_c), a=2,b=5\), order \(\mathbb Z[i_c][1,I,J,K]\). In the residue field at \(\pi=2+i_c\) (norm 5), 2 is nonsquare and \(5=\pi\bar\pi\) has valuation one. The same argument after clearing denominators and removing common powers of \(\pi\) proves division. Here \(i_c\) is the central imaginary scalar, not I.

Both integral spans are orders by the multiplication relations, norm-one units form a group with inverse given by reduced conjugation. Classical arithmetic lattice theory (Borel–Harish-Chandra and Godement compactness for the anisotropic rational group, e.g. [Jahangiri](https://arxiv.org/abs/0902.3794) real model context) makes the norm-one order groups cocompact lattices in \(SL_2(\mathbb R)\) and \(SL_2(\mathbb C)\) respectively: the algebra splits at the indicated archimedean place, is division over its field, and C has just one complex place. Maximality is not required; discreteness also follows directly from the additive order lattice. Let \(\Gamma\) be the projective image of \(\mathcal O^1(3)=\{x:Nx=1,\ x\equiv1\bmod3\mathcal O\}\). It is normal finite index, since the residue ring is finite. If its projective image has finite order then the lift has roots-of-unity eigenvalues and trace real in [-2,2]. Its scalar coefficient is an integer (or real Gaussian integer), necessarily −1,0,1; congruence picks 1. Finite order is diagonalizable, trace 2 then identity. Also −1 is not in the congruence kernel. Thus both quotients are genuine closed orientable manifolds.

## 2. Exact based displacement versus intrinsic axis mark

In the determinant-one Hermitian model, the basepoint is identity, and x acts by \(P\mapsto xPx^*\). From (1) and the Lorentz pairing,
\[
\cosh d(o,xo)=\tfrac12{\rm tr}(xx^*)=|x_0|^2+a|x_1|^2+b|x_2|^2+ab|x_3|^2 .
\]
In R with norm one this is \(1+4x_1^2+6x_2^2\). The tangent direction to \(P_x=xx^*\ne I_2\) is \((P_x-\cosh(d_x)I_2)/\sinh(d_x)\); its pairing with the analogous direction for y is \(({\rm tr}(P_xP_y)/2-\cosh d_x\cosh d_y)/(\sinh d_x\sinh d_y)\). These are based displacement and angle, not translation-length or perpendicular invariants.

For oriented loxodromics x,y normalize their traceless parts to involutions \(U=(x-{\rm Tr}(x)I_2/2)/\sqrt{{\rm Tr}(x)^2/4-1}\), V similarly with square root chosen to match orientation. Transporter c yields \(V'=cVc^{-1}\), and
\[
Z=\tfrac12{\rm tr}(UV')
=\frac{2{\rm tr}(xcyc^{-1})-{\rm tr}(x){\rm tr}(y)}
{\sqrt{({\rm tr}(x)^2-4)({\rm tr}(y)^2-4)}}.
\tag{2}
\]
Here denominator is product of chosen signed roots. Reversing one axis changes sign; projective lifts do not change the oriented involution.

**Complex distance lemma.** If \(Z^2\ne1\), the signed complex distance \(\delta_c=d+i\phi\) (with compatible choices of orientation) satisfies \(\cosh\delta_c=Z\), hence
\[
\cosh d=(|Z+1|+|Z-1|)/2,\qquad \cos\phi=(|Z+1|-|Z-1|)/2.
\]
Proof. U,V' square to identity, trace zero. Cayley–Hamilton gives \(UV'+V'U=2ZI_2\). The involution \(W=(UV'-V'U)/(2\sqrt{Z^2-1})\) anticommutes with both. The projective half-turn \(i_cW\) fixes its own geodesic axis and interchanges the endpoints of each of U,V', reversing each. Thus both axes meet it perpendicularly at their respective fixed midpoint of reversal. Conjugate W diagonal; U,V' have forms \(\left(\begin{smallmatrix}0&r\\r^{-1}&0\end{smallmatrix}\right)\) and analogous s, with arcs ending at ±r,±s. They meet the vertical perpendicular at heights \(|r|,|s|\), with angle difference \(\arg r-\arg s\). The signed complex distance is \(\log(r/s)\) modulo orientation conventions, so cosh equals Z. The half-angle identities give \(|\cosh(d+i\phi)\pm1|=\cosh d\pm\cos\phi\). For real \(|Z|<1\) axes intersect with angle \(\arccos Z\); for real \(|Z|>1\) distance is \(\operatorname{arcosh}|Z|\); nonreal Z implies positive distance and nonzero transverse twist. For \(Z^2=1\), conjugating U diagonal forces product of offdiagonals of V' to be zero (involution equation), hence a shared eigenline. In a discrete cocompact group shared single endpoint impossible by triangular contraction, as in [surface incidence](surface-incidence.md); coincident axes are excluded. Full primitive cyclic stabilizers, rather than the cyclic subgroups of arbitrary proper powers, must be used to avoid duplicated double cosets.

## 3. Real model R: primitive and explicit triple equal lengths

Let \(g=3+2I,\ h=2+J\), norm 1. Their axes have normalized involutions \(I/\sqrt2,J/\sqrt3\), giving Z=0 and orthogonal crossing at o. \(g^2=17+12I,\ h^3=26+15J\) are both congruent −1 mod3; the projective representatives \(G=-g^2,H=-h^3\) lie in \(\mathcal O^1(3)\) and are primitive. To prove this, the orientation-preserving axis stabilizer of I is in \(\mathbb Z[I]\). All positive norm-one units are powers of \(3+2\sqrt2\): any unit strictly between 1 and that value has integer \(\sqrt2\)-coefficient 1, implying \(x^2=3\), impossible; rescale by a power into the minimal interval. Mod3 the g powers are scalar ±1 first at even exponents. Thus the primitive subgroup projectively is generated by G. For J use the fundamental unit \(2+\sqrt3\), since no positive integer coefficient smaller than 1; scalar ±1 first at multiples of 3, so H is primitive. Orientation reversal stabilizers are torsion, excluded in \(\Gamma\). Lengths are \(4\operatorname{arcosh}3\) and \(6\operatorname{arcosh}2\).

For transporter \(c_m=h^{3m}g^2,\ m\) positive odd, the product is congruent 1. Write \(g^2=x+yI,\ h^{3m}=u+vJ\). Direct multiplication:
\[
g^2Jg^{-2}=(x^2+2y^2)J+2xyK,\quad
h^{3m}Kh^{-3m}=(u^2+3v^2)K-6uvI,
\]
hence the I-coefficient of \(c_mJc_m^{-1}\) is \(-12xyuv\), and \(Z=-4\sqrt6xyuv\). At m=1 the perpendicular has \(\cosh d=318240\sqrt6\), contrasting with the orthogonal crossing at identity. uv grows strictly, proving distinct admitted connectors as m increases. Vertex lengths fixed throughout.

Three primitive equal-length elements \(h^aG h^{-a},a=0,1,2\), all belong to the normal congruence group. If two were conjugate up to orientation reversal by \(k\in\mathcal O^1(3)\), the element \(h^{-b}kh^a\) would preserve the I-axis. Its matrix is diagonal or antidiagonal, i.e. either quaternion \(x_2=x_3=0\) or \(x_0=x_1=0\). Mod3, however, \(h^{a-b}\) for exponent ±1,±2 has both scalar and J components nonzero. Contradiction. This proves an exact multiplicity-three primitive length in an actual closed arithmetic surface, not mere conjugacy in the bigger group.

## 4. Model C: explicit irrational rotational holonomy and skew pair

For loxodromic trace t and complex length \(\ell+i\theta\), use \(t=2\cosh((\ell+i\theta)/2)\) to obtain
\[
\cosh\ell=(|t|^2+|t^2-4|)/4,\quad
\cos\theta=(|t|^2-|t^2-4|)/4,\quad
\sinh\ell\sin\theta={\rm Im}(t^2/2-1).
\]
Take \(u=(2+2i_c)+(1+2i_c)I+J\), norm 1, trace \(4+4i_c\), based displacement cosh=23. Then \(\cosh\ell=8+\sqrt{65}\), \(\cos\theta=8-\sqrt{65}\), sin positive. Rotation not a rational multiple of \(2\pi\): if its exponential were a root of unity, all conjugates of \(2\cos\theta=16-2\sqrt{65}\) would lie in [-2,2], contrary to the other conjugate. Direct calculation gives
\[
u^5=(-1718-2358i_c,\,-831-2142i_c,\,-1023-96i_c,0)\equiv1\bmod3 .
\]
Hence there is an actual closed geodesic with infinite-order rotational holonomy; its primitive generator also has irrational rotation because a nonzero power does. This is geometric holonomy, not yet a unitary representation of the entire fundamental group.

In C take real-axis elements \(g_0=3+2I,\ h_0=9+4J\), whose fourth powers belong to \(\Gamma\). Their axes cross orthogonally at o. With \(c=u^5\) compute
\[
cJc^{-1}=(-6444810-22710420i_c)I+(-15590411+14240016i_c)J+(-7246356+11278908i_c)K.
\]
Thus \(Z(g_0,h_0;c)=\sqrt{2/5}(-6444810-22710420i_c)\) is nonreal, an exact skew common perpendicular in a genuine closed arithmetic H³ quotient. Its real distance and nonzero twist follow from (2). We do not assert the displayed fourth powers are primitive; take their full primitive axial stabilizers, whose axes and transporter are the same. The trace-lattice multiplicity and shrinking-window consequences for both models are proved in [spectral-windows](spectral-windows.md).

The verifier implements Gaussian integer and quaternion arithmetic with exact norm, congruence, conjugation, Pell powers and complex pair checks.

