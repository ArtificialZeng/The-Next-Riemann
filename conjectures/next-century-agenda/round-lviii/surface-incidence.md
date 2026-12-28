# Exact closed genus-two transporter separation and self-perpendicular tower

The geometry here is an actual closed hyperbolic surface, not an abstract free-group test.

## 1. Rational pants realization

Let \(P\) be the hyperbolic pair of pants with all three boundary lengths \(2\log2\), built by gluing two right-angled hexagons with alternate side lengths \(\log2\). Double it isometrically along the three geodesic boundaries. The resulting closed orientable genus-two surface \(M\) is smooth of curvature \(-1\), and the fold map (identity on one copy, reflection of the other) is a continuous retraction onto P. Consequently \(F_2=\pi_1(P)\) injects into \(\Gamma=\pi_1(M)\) and is a retract. Let \(a,b\) be oriented first and second boundary generators, so the third boundary is represented up to inversion by ab. Both are primitive in \(\Gamma\): a proper power equation retracts to one in \(F_2\), impossible by free abelianization. They remain nonconjugate, even up to inversion.

Choose the following rational \(SL_2(\mathbb R)\) lifts of the two holonomies:
\[
A=\begin{pmatrix}2&0\\0&1/2\end{pmatrix},\qquad
B=\begin{pmatrix}-5/2&1\\-27/2&5\end{pmatrix}.
\tag{1}
\]
Here is the direct geometric identification. The right-angled hexagon cosine law gives the common perpendicular length D between the first two boundary lifts:
\[
\cosh D=\frac{\cosh(\log2)+\cosh^2(\log2)}{\sinh^2(\log2)}=5 .
\]
The boundary orientations with the interior on the same side induce opposite tangents along the common perpendicular, so their oriented axis parameter is \(-\cosh D=-5\). Choose positive trace lifts, each trace \(5/2\). Put A in diagonal form. For B, its normalized traceless diagonal entry relative to A is \(-5\), giving diagonal entries \(-5/2,5\), since its half-trace is \(5/4\) and \(\sinh(\log2)=3/4\). Determinant one forces product of off-diagonal entries \(-27/2\). Rescaling by the diagonal centralizer and, if necessary, reversing the upper-half-plane model by an isometry gives (1). This argument constructs the matrices from the actual hyperbolic hexagon; it does not infer discreteness merely from traces. Their product has trace \(-5/2\), as required for the third boundary. The axis of A has ideal endpoints \(0,\infty\) and B has endpoints \(2/9,1/3\).

## 2. Exact distance and connector certificates

For hyperbolics G,H in \(SL_2(\mathbb R)\) having positive trace, put \(C_G=\operatorname{tr}G/2\), \(S_G=\sqrt{C_G^2-1}\), \(J_G=(G-C_GI)/S_G\), and likewise for H. Thus \(J_G^2=I\) and
\[
z(G,H)=\tfrac12\operatorname{tr}(J_GJ_H)
=\frac{\operatorname{tr}(GH)/2-C_G C_H}{S_GS_H}.
\tag{2}
\]
When axes are distinct and disjoint with no common endpoint, \(|z|=\cosh d\); for crossing axes, \(z=\cos\theta\) with the signed orientation convention. One can prove (2) geometrically by conjugating G to the vertical axis and representing the unit normal of an oriented geodesic in the Lorentz plane of traceless matrices with form \( \frac12\operatorname{tr}(XY)\) (signature (2,1)). The normals have unit norm, and their inner product equals the oriented angle cosine at crossings or ±cosh of perpendicular length for disjoint lines. Equivalently if H's endpoints are x,y, direct diagonalization gives \(z=\pm(x+y)/(x-y)\); opposite signs xy<0 give modulus <1, equal signs give modulus >1, and modulus one is the shared-endpoint boundary.

For the ordered pair (a,b), take connectors \(c_1=1,c_2=ba\). They lie in distinct \(\langle a\rangle\backslash\Gamma/\langle b\rangle\) classes since retraction would otherwise give \(ba=a^i b^j\) in free normal form. Exact computation using (1),(2):
\[
z(A,B)=-5,\qquad z(A,BA B(BA)^{-1})=-145/2 .
\]
Thus both are genuine unique positive-length perpendiculars, the lengths of the vertex geodesics are identical in both incidences; no claim of identical connector length is needed.

**Self tower.** For \(n\ge1\), take (a,a,[b^n]). These double cosets are all distinct (retract, then compare b-exponent in abelianization). For \(C=\begin{pmatrix}p&q\\ r&s\end{pmatrix}\) of determinant one, \(z(A,CAC^{-1})=ps+qr=1+2qr\). By Cayley–Hamilton, if \(u_0=0,u_1=1,u_{n+1}=(5/2)u_n-u_{n-1}\), then \(B^n=u_n B-u_{n-1}I\) and \(u_n=(2^n-2^{-n})/(2-2^{-1})\). Hence
\[
\boxed{\cosh d(A,B^n A)=27u_n^2-1,\quad n\ge1.}
\tag{3}
\]
The notation on the left denotes distance between axes \(A_a,B^n A_a\), not displacement of matrices. In particular n=1,2 give \(26,671/4\). Since \(u_n\ge1\), every connector is admissible. Equation (3) proves an infinite exact self-incidence family on one fixed primitive geodesic in an actual genus-two surface; \(d_n=2n\log2+\log24+o(1)\), using \(u_n\sim(2/3)2^n\) and \(\operatorname{arcosh}x=\log(2x)+o(1)\). This is an explicit one-dimensional subfamily, not the count of all self-perpendiculars.

## 3. Exact finite nonabelian mark

Let \(s=(12),t=(23)\) and send \(a\mapsto s,b\mapsto t\) under the fold retraction to \(F_2\) and its surjection onto \(S_3\). Take the real unitary standard representation (permutation representation on \(\mathbb R^3\) minus the invariant line). Its trace is the number of fixed letters minus one. Every transposition has trace 0, identity 2, three-cycle −1. In the pair example \(c_1=1\) gives \(st\) a 3-cycle and \(c_2=ba\) gives \(s(ts)t(ts)^{-1}=1\) since \((ts)t(ts)^{-1}=s\). Thus the mixed bilinear word trace is −1 vs 2 at identical vertex geodesics. In the self tower, \(s t^n s t^{-n}\) is identity for even n and a 3-cycle for odd n:
\[
\boxed{\operatorname{tr}\rho(a b^n a b^{-n})=2\ (n\text{ even}),\qquad -1\ (n\text{ odd}).}
\]
Every single-geodesic mark of the vertex remains exactly zero. This shows pointwise information loss on the closed surface. However the entire atomic marked axis current together with the incidence kernel determines all marks; the obstruction is to separate single-class summaries, not to any imaginable reconstruction.

## 4. Boundary of the axis domain

A torsion-free cocompact subgroup of \(PSL_2(\mathbb C)\) has no distinct axes sharing exactly one endpoint. Conjugate the shared endpoint to infinity and the other endpoint of G to 0. H has an upper triangular lift with nonzero off-diagonal entry if it does not preserve 0. Conjugates \(G^{-n} H G^n\) are distinct and converge (the off-diagonal entry shrinks exponentially), contradicting discreteness. If both endpoints are shared, the subgroup fixing them is a discrete subgroup of \(\mathbb R\times SO(2)\) in translation/rotation coordinates. Its projection to translations is discrete because the rotation factor is compact; its kernel is finite and hence trivial by torsion-freeness. Therefore it is cyclic. Endpoint-swapping isometries preserving the axis in an orientable torsion-free hyperbolic lattice would have a fixed point on that axis, also excluded. Primitive classes in this stabilizer differ only by reversal. The same assertions hold in the real plane.

The trace domain \(|z|=1\) is not a positive perpendicular and axes intersecting in the plane have distance zero. Their angle remains encoded in z; e.g. vertical axis and a semicircle with endpoints -1,2 have \(|z|=1/3\), so unsigned cosine 1/3. An ambient near-shared-endpoint pair with endpoints \(\epsilon,1\) relative to vertical axis has \(|z|=(1+\epsilon)/(1-\epsilon)\to1\); hence \(d\asymp 2\sqrt\epsilon\). These are exact geometry calibrations in the continuous isometry group, not allegations of such pairs among fixed bounded-length lattice elements. Discreteness rules out shared endpoints, not all shrinking-distance families with moving lengths.

See the verifier for rational matrix checks, actual permutations and rational hyperbolic axis data.

