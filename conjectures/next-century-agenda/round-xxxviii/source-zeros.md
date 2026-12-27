# Actual SU(N) source integrals and a finite-torus winding obstruction

**Scope.** The following are exact compact-group and two-dimensional gauge calculations, not a proof or counterexample of the four-dimensional infinite-time vacuum axiom. We distinguish arbitrary finite periodic Gibbs ensembles from the vacuum limit, and 2D area scaling from the 4D logarithmic trajectory.

## 1. Independent Haar holonomies: exact character moments and sources

For Haar U in SU(N) put W=Re Tr U/N and Z_N(z)=E exp(N²z W). Weyl integration on U(N), expansion of the one-eigenvalue weight exp(Nz cos theta) in Fourier modes I_j(Nz), and projection onto determinant 1 give

    Z_U(N,z)=det[I_{i-j}(Nz)]_(0<=i,j<N),
    Z_SU(N,z)=sum_{l in Z} det[I_{i-j+l}(Nz)]_(0<=i,j<N).

For the first identity expand the two Vandermonde determinants and integrate each eigenangle; for the second take the Fourier series in the determinant angle and evaluate it at angle zero. Absolute convergence on compact source sets follows from the factorial decay of I_j for fixed argument, so differentiation and summation are allowed. The extra determinant winding sectors are real mathematical contributions. Estimates of their nonperturbative smallness at particular real z cannot simply be continued uniformly over complex z near a zero of the leading factor.

For N=2 specifically, Weyl measure for eigenvalues e^(±i theta) is (2/pi)sin²(theta)dtheta. Thus Z_2(z)=2 I_1(4z)/(4z), with zeros ±i j_{1,k}/4 (j_{1,k} the positive zeros of J_1). The ordinary U(N) Gross–Witten–Wadia critical coupling in this source convention is real z=1 (and the reflected negative point), not the assertion that the complex zero set is the unit circle. See [Gross–Witten](https://doi.org/10.1103/PhysRevD.21.446), [Wadia](https://doi.org/10.1103/PhysRevLett.45.725). Real-axis planar free energy cannot by itself establish an all-N source disk.

For independent Haar U,V put C=[U,V]. Two Schur averages imply E chi_lambda(C)=1/d_lambda, since averaging U V U* first gives (Tr pi_lambda(V)/d_lambda) I, and character orthogonality integrates the modulus squared. In contrast Haar U has zero character mean except at the trivial representation. Therefore the exact commutator source is

    Z_comm(N,z)=sum_lambda c_lambda(Nz)/d_lambda,

where c_lambda(t) is the Haar inner product of exp(t Re Tr g) with chi_lambda(g). This convention fixes the factor d_lambda. The Taylor coefficients can be calculated without numerical integration by multiplying fundamental and dual characters. In particular

    E Tr C=1/N,
    E |Tr C|²=1+1/(N²-1),
    E (Tr C)²=4/(N²-1),
    N² Var(Re Tr C/N)=1/2*(1+5/(N²-1))-1/N².

The tensor decompositions are F x F*=1+adj and F x F=Sym² F+Lambda² F, of dimensions N(N+1)/2 and N(N-1)/2. These give the formulas for every N>=2, including the trivial exterior square for SU(2). The planar variance tends to 1/2, but second order alone says nothing about a uniform source disk.

For SU(2) write unit quaternions U,V. The scalar part of the commutator is 1-2|Im U x Im V|². The squared imaginary lengths are independent Beta(3/2,1/2); the squared sine of the angle between independent uniform sphere directions is Beta(1,1/2), independent of lengths. If Q is their product,

    W_C=1-2Q,
    E Q^j=(3/2)_j (1)_j/(2)_j²,
    Z_comm(2,z)=e^(4z) 2F2(3/2,1;2,2;-8z).

In particular E W_C=1/4, Var W_C=13/48. For all real SU(2) normalized marks |W|<=1, their source is zero-free for |Im z|<pi/8, since at every real tilt the phases lie in an open common half-plane. The supporting script certifies a zero of this commutator source within radius 1/1000 of -0.177654+0.851344i, using rational Taylor coefficients, Rouché, and a geometric exponential-tail majorant. It does not claim that this is globally the nearest zero.

### Exact higher moment algorithm

Represent a highest weight of SU(N) by an integer decreasing N-tuple lambda with last entry zero. Multiplying its character by chi_F (resp. chi_F*) adds (resp. subtracts) 1 in one position, keeping only decreasing tuples and subtracting the new last entry from all entries. Each surviving move has multiplicity one, with coincident outcomes added. To see the rule, multiply the Weyl alternating numerator by the symmetric sum of the coordinate characters (or inverses); terms with colliding shifted exponents vanish; every other shifted dominant numerator corresponds exactly to the listed move. Divide by the common Weyl denominator. Iterating from the trivial tuple computes the expansion of (chi_F+chi_F*)^m. The dimension is the exact Weyl product prod_(i<j)(lambda_i-lambda_j+j-i)/(j-i). For Haar moments retain the trivial coefficient; for commutator moments sum all coefficients divided by their dimensions. Divide by 2^m N^m for moments of W. Cumulants follow from the exact formal logarithm recurrence. This computes actual SU(N) integrals, not a spin proxy. The verifier checks finite ranges of N,m; finite-rank results do not prove large-N all-order source control.

## 2. A genuine finite periodic 2D SU(N) Wilson countermodel

Let r=N-1 and normalize the one-plaquette kernel

    k_beta(g)=Z_beta^(-1) exp(N beta Re Tr g),
    a_lambda=(1/d_lambda) integral k_beta(g) conjugate chi_lambda(g) dg.

For beta>0, 0<a_lambda<=1: expand the exponential in nonnegative powers of the fundamental and its dual; all irreducibles appear in some tensor power. Strict a_lambda<1 for nontrivial lambda follows because the kernel has full support and the character bound is not identically equality with constant phase.

For a torus with P faces, tree gauge and repeated plaquette convolution leave density k_beta^{*P}([A,B]) for the two winding holonomies. This is obtained by integrating the dual tree, using Haar invariance under multiplication, until the remaining face relation is the commutator. Its character expansion is sum d_lambda a_lambda^P chi_lambda([A,B]). Schur averaging over B gives the exact marginal on A:

    dnu_beta,P(A)=[sum a_lambda^P |chi_lambda(A)|² / sum a_lambda^P] dHaar(A).  (1)

The same formula for the heat-kernel model replaces a_lambda^P by exp(-t C_lambda), with t the total heat time (normalization of the Casimir absorbed into t).

**Theorem (flat holonomy limit).** Fix N and P. As beta→infinity, the law (1) on class functions tends to uniform maximal-torus Haar, not group Haar. Likewise as t↓0 in the heat-kernel model.

Proof. The normalized Wilson density is exp(-beta V) divided by its integral, where V=N(N-ReTr g) has a unique nondegenerate minimum at 1. Laplace localization gives E d(g,1)=O_N(beta^-1/2). The representation derivative estimate |1-chi_lambda(g)/d_lambda|<=sqrt(C_lambda) d(g,1) follows from the bi-invariant Casimir sum of squares. Thus a_lambda>=1/2 for C_lambda<=c_N beta, and the number of such dominant integral weights is bounded below by c'_N beta^(r/2). In particular the denominator is >=c_(N,P) beta^(r/2).

For any fixed K, integration by parts on the compact group gives
a_lambda<=min(1,C_(N,K)(beta/C_lambda)^K) for nontrivial lambda. Indeed ||Delta^K k_beta||_1=O_(N,K)(beta^K). A derivative of total order n of exp(-beta V) is a sum of products with j derivative factors and prefactor beta^j. At least max(0,2j-n) factors have order one, vanish linearly at the nondegenerate minimum, and Gaussian concentration bounds the normalized integral by O(beta^(n/2)). Outside a fixed identity neighborhood exponential decay absorbs the differentiated powers. For the Casimir C_lambda growing quadratically in weight size, sum this polynomial bound over dyadic shells in any fixed proper affine weight sublattice. With KP>r/2 the sum of a_lambda^P on that sublattice is O_(N,P)(beta^((r-1)/2)). The heat-kernel case is the identical estimate with elementary Gaussian tails and t^-1 in place of beta.

Weyl integration and the Weyl character formula cancel the Vandermonde from |chi_lambda|², leaving the squared modulus of sum_w det(w) e^(i<w(lambda+rho),theta>). For a fixed Weyl-invariant trigonometric-polynomial test function, each off-diagonal term requires w(lambda+rho)-w'(lambda+rho)=nu for one fixed Fourier frequency nu. For w≠w', this lies in a proper affine sublattice of the rank-r weight lattice, so its normalized contribution tends to zero by the preceding estimates. Diagonal terms give exactly the uniform maximal-torus Haar integral, including the 1/|Weyl group| normalization. Trigonometric-polynomial density in continuous class functions proves the theorem. QED.

**Corollary (source zeros at O(1/N)).** For N>=3 the torus characters e^(i theta_j) and their inverses are distinct, nontrivial and orthogonal, so the real fundamental trace has mean zero and variance N/2 in the limiting maximal-torus law. Choose beta_N sufficiently large for each N, at P fixed, so for W=Re Tr A/N,

    N² Var(W)>=N/3.

This violates a rank-independent planar second-cumulant bound for a winding word on a fixed geometric torus. It also forces an actual complex source zero within radius 12/N, not merely a formal cumulant blowup. If E exp(N²zW) is zero-free on |z|<R, let g(z)=N^-2 log E exp(N²zW), branch g(0)=0. Since W is bounded by 1, Re g<=R. Carathéodory's estimate on the positive-real-part function R-g gives |g''(0)|<=4/R. As g''(0)>=N/3, the distance to the nearest zero is at most 12/N (take any smaller radius and pass to the supremum).

At fixed N the weak-coupling flat torus is thus not an innocent extension of a vacuum statement. The diagonal sequence chooses beta_N with P fixed (or equivalently small heat time); it is not the 4D UV band and does not preserve a matched positive-area continuum trajectory. The exact negative result is the all-N, arbitrary weak-coupling, finite periodic 2D extension of PPCC; it leaves the 4D stationary statement intact.

## 3. Infinite-time 2D vacuum: exact separation

For the spatial circle of M links the character transfer eigenvalue, divided by its vacuum eigenvalue, is a_lambda^M. Gauge invariance reduces states to class functions of winding holonomy. Positivity and a_lambda<1 give the unique trivial-character vacuum; its marginal is group Haar, not flat maximal-torus Haar.

For SU(2), a_n=I_(n+1)(4 beta)/I_1(4 beta) by Weyl integration against chi_n=sin((n+1)theta)/sin(theta). The Wilson-loop covariance for the fundamental winding mark is (1/4) a_1^(M |t_steps|), and a_1=1-3/(8 beta)+O(beta^-2) from the Bessel expansion. At spatial length L=Ma the corresponding physical rate is asymptotic to 3L/(8 beta a²), diverging in a formally transplanted 4D log band; genuine 2D continuum scaling instead requires beta proportional to a^-2. This only tests the winding observable, not all higher Wilson words.

On a planar disk, independent plaquette convolution gives E W=a_1^k and E W²=1/4+3 a_2^k/4 for an SU(2) simple loop enclosing k faces. For the finite P-face SU(2) torus, (1) gives the exact winding source

    M(z)=sum_(n>=0) a_n^P [I_0(4z)-I_(2n+2)(4z)] / sum a_n^P,

using the trigonometric identity for sin²((n+1)theta). The flat limit is I_0(4z), with roots ±i j_(0,k)/4, versus the vacuum Haar 2 I_1(4z)/(4z). The infinite-area-at-fixed-beta limit follows by dominated convergence of the summable coefficients; the flat limit follows from the theorem. Local uniform convergence of the bounded-mark mgfs follows from normal-family compactness, hence zeros converge in the Hurwitz sense around each isolated root.

## 4. Unresolved universal claims

The finite torus result is a real Wilson falsifier of the unrestricted periodic model. The fixed-rank commutator and fundamental calculations do not determine the minimum zero distance uniformly across all N, all complex sources and all words. The numerical source scans appended to this round are exploratory, except for the explicitly rational Rouché disks. The exact positive infinite-time calculation and the independent 2D continuum heat-kernel calibration in the UV manuscript are deliberately narrower than a theorem for every mixed word in arbitrary 2D Wilson ensembles. It would be mathematically false to assert the latter without time/geometry restrictions, and unjustified to extrapolate either to 4D.

## 5. A uniform all-rank positive source theorem on the holomorphic trace line

The one-sided complex source gives a clean all-N result, without assuming the real-source GWW asymptotics. Define H_N(z)=E_SU(N) exp(N z Tr U), corresponding to the tied complex sources z and i z for real and imaginary normalized traces. In the Toeplitz/Fourier projection proof use Fourier coefficients h_j=(Nz)^j/j! for j>=0, zero for negative j. The determinant for winding l<0 vanishes (first row zero). For l>=0 its value is

    (Nz)^(Nl) prod_(j=0)^(N-1) j!/(l+j)!.

Indeed after factoring the powers of Nz the matrix is [1/(l+i-j)!]; multiply row i by (l+i)! to get a falling factorial polynomial in l+i of degree j, monic. Its determinant is the Vandermonde prod_j j!, including zero entries when j>l+i. Thus

    H_N(z)=sum_(l>=0)(Nz)^(Nl) prod_(j=0)^(N-1) j!/(l+j)!.

The ratio of consecutive terms in modulus is at most (N|z|)^N/N!<=(e|z|)^N. For |z|<=1/(2e) and N>=2 the tail is bounded by 2^-N/(1-2^-N)<=1/3, hence **no zero uniformly in N**. On any smaller disk the nontrivial determinant windings are exponentially small in N. For U(N) the same holomorphic trace source is exactly 1 by scalar rotation. The inequality follows from log N!>=integral_1^N log x dx. This verifies determinant-sector suppression on this specific complex line, not all two-source parameters or the real-trace source Z_N. Character expansions alone do not automatically extend the result to the commutator source.

By the rational Rouché calculations, the ordinary SU(3) real-trace source also has a zero within 1/1000 of 0.368609+0.833851i. These two explicit disks certify source zeros away from zero at fixed ranks, not uniform lower bounds across ranks.

## 6. Exact bridge from the planar 2D Wilson face law to the heat-kernel calibration

For each **fixed** N, scale beta so that k/beta tends to a finite time t>0 for a loop enclosing k plaquettes. With metric <X,Y>=-N Tr(XY) the exponent N beta ReTr exp X equals N² beta - beta ||X||²/2 + O_N(beta ||X||^4). In exponential coordinates, the Haar volume Jacobian is smooth, even, and equals a nonzero constant at zero. Outside an identity neighborhood the Wilson density is exponentially small. Rescale X=beta^-1/2 Y in the normalized integral. For fixed representation lambda, the character Taylor expansion is

    chi_lambda(exp X)/d_lambda = 1+Tr d pi_lambda(X)/d_lambda
                                 +Tr d pi_lambda(X)^2/(2 d_lambda)+... .

The odd terms integrate to zero by inversion symmetry; the normalized Gaussian covariance in orthonormal metric coordinates is beta^-1 I+O_(N)(beta^-2). The sum of the second derivatives equals -C_lambda. Taylor remainder and Gaussian localization therefore give a_lambda=1-C_lambda/(2 beta)+O_(N,lambda)(beta^-2). It follows that (a_lambda)^k→exp(-t C_lambda/2). On a planar disk the exact independent face convolution then converges weakly to the heat law (density of characters in central continuous functions); products of finitely many disjoint face variables converge and so do their bounded word traces. This is the ordinary fixed-N 2D continuum Wilson-to-heat-kernel matching, with physical beta comparable to a^-2. It justifies the positive model of uv-renormalization.md as a 2D continuum calibration of Wilson theory with the proper 2D scaling. No uniformity of the constants in N, lambda, or the number of source marks has been proved here, so one may not commute the limits or assert the 4D trajectory theorem.

## 7. A real-source uniform complex disk for U(N) (classical Fredholm identity)

This separate comparator gives an all-rank positive result for the real-trace source in the unitary, not special-unitary, case. Use the classical [Borodin–Okounkov identity](https://arxiv.org/abs/math/9907165) in its [Hankel form](https://arxiv.org/abs/math/9909010). Its hypotheses hold for the nonvanishing analytic symbol phi(w)=exp(Nz(w+w^-1)/2) on every annulus, with zero winding and Wiener–Hopf factors exp(Nzw^±1/2). The identity is

    D_N(phi)=exp(N² z²/4) det(I-Q_N H(b) H(tilde c) Q_N),

where b=phi_-/phi_+, c=1/b, H(b)_(ij)=b_(i+j+1) and H(tilde c)_(ij)=c_(-i-j-1), i,j>=0; Q_N projects to indices >=N. The prefactor is the exponential of the sum of l times the two log-symbol Fourier coefficients (only l=1 survives).

Cauchy's coefficient bound on radius 2 for positive b indices and radius 1/2 for negative c indices gives |b_j|,|c_-j|<=2^-j exp(5N|z|/4), j>=0. Hence each of Q_N H(b) and H(tilde c) Q_N has Hilbert–Schmidt norm bounded by 2^(-(N+1)) exp(5N|z|/4)/(1-1/4) by summing the doubly geometric series. The product trace norm is at most

    (4/9) [exp(5|z|/2)/4]^N < 1

for |z|<=1/4, uniformly N>=2. Thus the Fredholm determinant does not vanish there by the convergent trace-log series. It moreover tends to 1 exponentially uniformly on that disk. This proves an all-N zero-free disk for the U(N) one-loop real-trace source (not its arbitrary mixed-word sources). The Fourier-projected SU(N) winding sum is not controlled by this estimate for its zero-shift term alone. The special-unitary two-source and commutator uniform disk remains a Phase-3 proof/attack target, with the preceding exact restricted results in hand. No 2026 theorem is used in this derivation.
