# Independent geodesic tensor currents, correlated sampling, and the singular connector kernel

## 1. Exact carrier

Let \(M=\Gamma\backslash\mathbb H^3\) be closed, oriented and torsion-free, \(\rho:\Gamma\to U(d)\) a finite dimensional unitary representation, \(\mathcal G=(\partial_\infty X)^2\setminus{\rm diagonal}\) the space of oriented axes. For a bounded length interval I set
\[
\mathcal J_{I,\rho}=\sum_{[g]\ {\rm primitive},\,\ell(g)\in I}\ \sum_{a\in\Gamma/\langle g\rangle}
\delta_{(aA_g,\rho(aga^{-1}))}.
\]
The axis stabilizer is cyclic as proved in [surface-incidence](surface-incidence.md), so this does not depend on the chosen coset representative. There are finitely many primitive conjugacy classes of bounded length: move an axis point into a compact fundamental set, then the element displacement is bounded, so proper discontinuity implies finitely many elements representing all such classes. The lifted axis current is locally finite: translate an axis meeting a fixed compact set using a representative for which a compact fundamental axis segment meets that set; again properness bounds the possibilities. All counts are ordered and oriented, and zero-length, coincident or asymptotic axes are excluded from the positive-perpendicular domain.

For admitted disjoint axes let \(r(A,B)\) be their positive perpendicular length and \(m(A,B)\) its midpoint. Choose nonnegative compactly supported smooth \(\chi\) on X with \(\sum_{\gamma\in\Gamma}\chi(\gamma x)=1\) (divide a bump whose translates cover X by its translate sum). For a bounded invariant geometric test D define
\[
K(A,B)=\chi(m(A,B))\,{\bf1}_{[R,R+\Delta]}(r(A,B))\,D(A,B),
\]
zero on all excluded axes. The following exact formula holds for any reduced or unreduced word \(w\in F_2\):
\[
\sum_{[g],[h]}\sum_{[c]\ {\rm admitted}}D(A_g,cA_h)
\operatorname{tr}w(\rho(g),\rho(chc^{-1}))
=\int K(A,B)\operatorname{tr}w(U,V)\,d\mathcal J_{I,\rho}(A,U)d\mathcal J_{J,\rho}(B,V).
\tag{1}
\]
The outer sum uses I and J independently. Indeed diagonal \(\Gamma\)-orbits of \(\Gamma/\langle g\rangle\times\Gamma/\langle h\rangle\) correspond to cyclic double cosets via \(a^{-1}b\). The stabilizer of each admitted pair is trivial: it fixes the unique midpoint, and no nontrivial point stabilizer exists. The trace mark is simultaneously conjugacy invariant; summing \(\chi\) over each orbit counts it once. All sums are finite on the support because bounded connector length forces both axes into a fixed compact neighborhood of the midpoint.

In a flat-bundle realization, \(E_\rho=(X\times\mathbb C^d)/\Gamma\), parallel trivialization upstairs identifies the two vertex holonomies with \(\rho(g),\rho(chc^{-1})\), up to a simultaneous conjugacy/inverse convention fixed by the deck action. Changing the double-coset representative \(c\to g^ich^j\) conjugates both by \(\rho(g)^i\). Thus (1) is precisely the coordinate-free flat-bundle transporter pairing.

## 2. Exact arbitrary-word tensorization

Write \(w=C_1\cdots C_L,\ C_i\in\{U,U^{-1},V,V^{-1}\}\). Put \(T_U(U)=\bigotimes_{i:\ U{\rm\ slot}}U^{\epsilon_i}\), \(T_V(V)=\bigotimes_{i:\ V{\rm\ slot}}V^{\epsilon_i}\), preserving order among slots. The inverses are transposes of conjugates because the matrices are unitary; these are finite polynomial tensors in the representation and its conjugate. Then there is a fixed linear contraction \(\mathcal C_w\) on \(T_U\otimes T_V\): interleave the slots and sum the entries \((j_i,j_{i+1})\) with \(j_{L+1}=j_1\). This is the trace-of-product identity for every word. Consequently (1) equals
\[
\mathcal C_w\left[\int_{\mathcal G^2}K(A,B)\,
d\mathcal T_{I,U}(A)\otimes d\mathcal T_{J,V}(B)\right],
\quad
\mathcal T_{I,U}=\int T_U\,d\mathcal J_{I,\rho},\ \mathcal T_{J,V}=\int T_V\,d\mathcal J_{J,\rho}.
\tag{2}
\]
This is a genuine bilinear pairing of two fully marked singleton axis currents. It does **not** imply that a theorem on only individual conjugacy classes or scalar counts controls the necessary tensor-valued current and singular kernel.

The geometric kernel is not rank one even in the universal cover. Along one reference geodesic choose four positions \(0,L,r,L+r,\ L>3r>0\). In a hyperbolic plane take four geodesics perpendicular to it. Their two-by-two perpendicular distances from first two to last two are \(r,L+r;L-r,r\). A narrow interval about r gives the exact identity incidence matrix, rank two. This example does not claim those axes are closed in an arbitrary quotient; the actual closed equal-length mark obstruction is in [closed-three-manifold](closed-three-manifold.md). Rank two is consistent with the bilinear pairing (2).

## 3. Sharp local geometric regularity boundary

In the hyperboloid model let p,q be connector feet, \(R=d(p,q)>0\), u,v oriented unit tangents with transported inner product \(\cos\phi=\langle u,v\rangle\). Writing \(A(s)=\cosh s\,p+\sinh s\,u,\ B(t)=\cosh t\,q+\sinh t\,v\) and observing \(\langle p,v\rangle=\langle u,q\rangle=0\) gives
\[
\cosh d(A(s),B(t))=\cosh R\,\cosh s\cosh t-\cos\phi\,\sinh s\sinh t .
\]
The Hessian at the feet is
\[
H=\begin{pmatrix}\cosh R&-\cos\phi\\-\cos\phi&\cosh R\end{pmatrix},
\quad\det H=\sinh^2R+\sin^2\phi,\quad
\|H^{-1}\|=(\cosh R-|\cos\phi|)^{-1}.
\tag{3}
\]
Thus on compact parameter regions with \(R\ge R_0>0\), the implicit-function bounds for the connector map cost at most a geometric constant times \((\cosh R_0-1)^{-1}\); the inverse Hessian really diverges like \(2R^{-2}\) for nearly parallel axes \(\phi=0\). This is not an assertion that every individual derivative attains this rate.

There is no continuous extension through coincident axes. Fix any point p on A and unit normal e, tangent u. Take \(q_R=\cosh R\,p+\sinh R\,e,\ B_R(t)=\cosh t\,q_R+\sinh t\,u\). Then \(B_R\to A\) while the unique connector midpoint tends to p and its direction to e. Both vary freely for a fixed limiting pair (A,A). Smooth compact midpoint cutoffs do not remove this singularity. These exact geometry statements are continuous-group calibrations; one cannot deduce a sequence of closed-geodesic incidences of any prescribed sizes from them alone.

## 4. Quantitative marginal transfer and its failure conditions

In compact test domains suppose normalized full **marked current** marginals \(\mu_N,\nu_N\) have bounded-Lipschitz error \(\eta_N,\epsilon_N\). Tensor difference
\[
\mu_N\otimes\nu_N-\mu\otimes\nu=(\mu_N-\mu)\otimes\nu_N+\mu\otimes(\nu_N-\nu)
\]
gives test error \(\|F\|_{\rm BL}(\eta_N+\epsilon_N)\). Normalized unitary word trace satisfies the telescoping Lipschitz bound \(L\max(\|U-U'\|,\|V-V'\|)\); use unitary inverse isometry and \(|\operatorname{tr}D|/d\le\|D\|\). Thus smoothly tapered fixed positive-separation kernels contract known effective full marked currents, if those hypotheses actually hold. Sharp windows require strip mass control: approximate the indicator by a taper across width \(\zeta\), and bound resulting error by the strip masses under empirical and limit measure plus discrepancy times the taper norm. If the limiting strip mass is \(O(\zeta)\) and a second taper bounds the empirical strip similarly up to discrepancy, fixed positive separation gives \(O(\zeta+(\eta_N+\epsilon_N)/\zeta)\); moving separation introduces (3). Neither strip control nor the requisite full marked current follows from a scalar length-holonomy PGT without extra proof.

**Coupled carriers.** Self-orthogeodesics restrict \([g]=[h]\), not independent labels. The carrier is the diagonal sum of products of individual lifted axis currents, not the product of the two sums. Equivalently retain vertex class labels and use an indicator of equality in (1); it is still a bilinear pairing with that **singular** label kernel, so a claim of impossibility of any factorization would be false. A window \(|\ell_g-\ell_h|\le\Delta(L)\) also inserts a nonseparable length kernel, not a mysterious new algebraic operation. A connected k-vertex incidence graph with independent vertices and specified connectors can be represented by k-fold currents with an incidence kernel and contraction; cycles, dependent labels and repeated vertices create genuine joint constraints, not a product of separate one-point scalar character distributions. Arbitrarily strong full marked-current control might subsume these too. The obstruction is information loss under marginal summaries, not logical independence of conjectures.

## 5. Sharp finite information separations

Let s,t be distinct transpositions of S3 in the standard representation W. Their individual conjugacy characters (all powers, in every representation) agree, but trace \(W(s)^2=2\), trace \(W(s)W(t)=-1\). Let the marginal law be \(\mu=(\delta_{W(s)}+\delta_{W(t)})/2\). The independent coupling, diagonal coupling and antidiagonal coupling have identical marginals yet mixed trace means \(1/2,2,-1\), respectively. This is the exact information loss from dropping label matching in self incidence; the geometric closed example has actual group elements, not just this abstract coupling.

For higher cycles, choose independent uniform \(g_1,g_2,g_3\in S_3\), set \(U_{12}=g_1^{-1}g_2,U_{23}=g_2^{-1}g_3,U_{31}=g_3^{-1}g_1\). Each edge is uniform and every pair is independently uniform (count the six preimages of any prescribed pair), but \(U_{12}U_{23}U_{31}=1\) identically. The mixed standard trace is 2 versus mean 0 for three independent uniform elements with the same all proper marginals. In geometric terms coherent common-lift transitions telescope exactly; cycles of actually chosen connectors may lift to a different endpoint and carry monodromy, so they must record that deck element rather than falsely impose identity on every quotient loop.

These exact rank/trace/marginal tests are verified algebraically. They show what must be retained in a central law; they do not prove a new rapid mixing or sharp arithmetic spectral theorem.

