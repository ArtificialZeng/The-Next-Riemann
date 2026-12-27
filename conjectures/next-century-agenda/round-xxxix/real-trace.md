# A uniform special-unitary real-trace source disk

**Theorem.** For all N>=2 and Haar U in SU(N),
 
    Z_N(z_R,z_I)=E exp[N(z_R ReTr U+z_I ImTr U)]

is nonzero whenever |z_R|+|z_I|<=1/32. In particular the real-trace complex source Z_N(z,0) has an unconditional rank-independent disk of radius 1/32. The proof controls every determinant winding, including winding larger than N. This is a genuine SU(N) compact-group result, not an interacting Wilson 4D result.

## 1. Exact Fourier projection

Write t_+=(N/2)(z_R-i z_I), t_-=(N/2)(z_R+i z_I) and phi(w)=exp(t_+w+t_-/w). Let D_M(phi)=det[phi_(i-j)]_(0<=i,j<M). Weyl integration proves the U(M) formula with this symbol by expanding the two Vandermonde determinants. Fourier projection onto unit determinant gives the SU(N) source as

    Z_N(z_R,z_I)=sum_(ell in Z) D_N(w^ell phi).

This is exactly the shifted Bessel determinant series for z_I=0. The sign of ell is immaterial as both signs are included. For fixed N, symbol coefficients have exponential decay of every fixed rate, so the Fourier series is absolutely convergent (one may also use the contour estimate and complementary minors below). Define E=exp(t_+t_-), the nonzero Szegő prefactor.

## 2. Uniform unshifted factor (classical identity)

We use the classical [Borodin–Okounkov identity](https://arxiv.org/abs/math/9907165), in [Hankel form](https://arxiv.org/abs/math/9909010). Its hypotheses hold for a nonzero analytic symbol with zero winding and Wiener–Hopf factors phi_+=exp(t_+w), phi_-=exp(t_-/w). It gives

    D_M(phi)=E det(I-Q_M H(b)H(tilde c)Q_M),
    b=phi_-/phi_+, c=1/b,
    H(b)_(ij)=b_(i+j+1), H(tilde c)_(ij)=c_(-i-j-1).

All indices in the semi-infinite matrices start at zero and Q_M projects onto indices >=M. By Cauchy at radius 2 for b_j and radius 1/2 for c_-j, these coefficients for j>=0 are bounded by 2^-j exp(A), where A=(5/4)N(|z_R|+|z_I|) bounds both 2|t_+|+|t_-|/2 and the swapped expression. Squaring and summing doubly geometric series gives a Hilbert–Schmidt norm bound (2/3) 2^-M exp(A) for each shifted Hankel factor. Thus their product has trace norm at most

    delta_M=(4/9)4^-M exp(2A).

For N>=5 and M>=N in the proposed source ball, delta_M<1/1000 (the exact rational proof is below). The determinant differs from 1 by at most exp(delta_M)-1, by the exterior-power determinant series bound. Therefore D_N nonzero, and |D_M(phi)/D_N(phi)|<=2 simultaneously for M>=N. No large-N approximation or fixed winding assumption is involved.

## 3. Complementary-minor estimate valid for all windings

Let T be the Toeplitz operator on ell²(nonnegative integers) and S the unilateral shift. For any complex alpha,beta,

    T(exp(alpha w+beta/w))=exp(beta S*) exp(alpha S),
    R:=T(exp(alpha w+beta/w))^-1=exp(-alpha S) exp(-beta S*).

This exact factorization follows by multiplying triangular Toeplitz matrices: coefficients sum over intermediate index k>=max(i,j), so no truncation at k=0 is lost. In particular ||R||<=exp(A') for A'=|alpha|+|beta|. Reversing the triangular factors is not the same as the Toeplitz operator of the reciprocal symbol: explicitly

    R_ij = sum_(0<=k<=min(i,j)) (-alpha)^(i-k)(-beta)^(j-k)/[(i-k)!(j-k)!],
    T(exp(-alpha w-beta/w))_ij = same sum over k<=min(i,j).

The missing k<0 terms form a product of Hankel matrices with entries (-alpha)^(i+h)/(i+h)! and (-beta)^(j+h)/(j+h)!, h>=1. On the tail i,j>=M their product trace norm is bounded by

    (4/9)4^-M exp(2A'),

using Cauchy at radius 2 and the same geometric sums. The compression of the Toeplitz reciprocal symbol to this tail is itself the same semi-infinite Toeplitz operator after shifting indices. Its inverse has norm <=exp(A') by its triangular factorization. Hence if exp(A')delta'_M<1/2 with delta'_M=(4/9)4^-M exp(2A'), the tail block Q_M R Q_M is invertible there, with inverse norm <=2exp(A'), by a Neumann series.

Writing P=I-Q_M, block elimination of R (whose inverse is T) then gives the actual finite Toeplitz inverse

    [P T P]^-1= P R P - P R Q_M (Q_M R Q_M)^-1 Q_M R P.

For clarity, multiplying R on the left and right by block unit triangular matrices diagonalizes it to this Schur complement and Q_M R Q_M; inverting proves the displayed formula. Thus its norm is <=exp(A')+2 exp(3A')<=3 exp(3A').

Now put M=N+ell for any positive ell. D_N(w^-ell phi) is the determinant of the submatrix of T_M(phi) in rows ell,...,ell+N-1 and columns 0,...,N-1. By Jacobi's complementary-minor identity its absolute value is |D_M(phi)| times the absolute determinant of the ell-square inverse submatrix with rows N,...,N+ell-1 and columns 0,...,ell-1. Conjugate T_M(phi) by diag(2^i): this gives T_M(exp(2t_+ w+(t_-/2)/w)). Apply the inverse-norm result to alpha=2t_+, beta=t_-/2, A'<=A. Conjugation multiplies that inverse subdeterminant by 2^(N ell), since the sum of its row indices minus column indices equals N ell, even when ell>N. The absolute determinant of an ell-square block is bounded by its operator norm to power ell. We conclude

    |D_N(w^-ell phi)/D_N(phi)| <= 2 [3 exp(3A) 2^-N]^ell.

For the other shift use diag(2^-i), so alpha=t_+/2,beta=2t_-, with the identical bound. This proves an all-ell uniform relative estimate, not merely an absolute perturbation of a large oscillatory integral.

## 4. Explicit constants and Rouché

At |z_R|+|z_I|<=1/32 one has A<=5N/128. Set q_N=3 exp(15N/128)2^-N. For N>=5 it decreases (ratio exp(15/128)/2<1), and q_5<11/64 because

    exp(75/128)<exp(3/5)
      <=1+3/5+(3/5)^2/2+(3/5)^3/[6(1-3/20)]<11/6.

The tail Neumann coefficient exp(A)delta_M is <=(4/9)4^-N exp(15N/128), also decreasing, <1/1000 at N=5. This justifies every inverse and determinant estimate above. Summing both nonzero winding signs relative to D_N gives at most

    4 q_N/(1-q_N) < 44/53 < 1.

Rouché, or the reverse triangle inequality, excludes a zero in the whole source ball. For 2<=N<=4 use directly |Im[N(z_R ReTr U+z_I ImTr U)]|<=N²(|z_R|+|z_I|)<=1/2<pi/2: every integrand has strictly positive real part, giving the same conclusion.

In addition the relative winding sum is exponentially small in N on this ball, *relative to the possibly small unshifted determinant*. This is stronger than real-axis determinant-instanton asymptotics. On compact smaller balls the normalized log-pressure is holomorphic, and its derivatives obey a factorial bound uniformly in N: on any complex line in the normalized source l1 ball, Re(N^-2 log Z)<=|z_R|+|z_I| and branch log Z(0)=0. Apply Borel–Carathéodory or the positive-real-part coefficient bound to bound directional derivatives, then use multilinear polarization; the m^m/m! polarization cost is at most e^m, absorbed into C^m. This is a coincident fundamental-mark calibration, not physical-distance clustering.

## 5. All powers of one holonomy (conservative weighted radius)

The proof extends to phi(w)=exp(sum_(j>=1)(t_j w^j+s_j w^-j)), finite Laurent polynomial, under sum 4^j(|t_j|+|s_j|)<=N/100. For the unshifted BO factors Cauchy's bounds are <= exp(N/100)2^-j and E=exp(sum j t_j s_j). The conjugated factors use coefficients 2^j t_j,2^-j s_j (or swapped), whose absolute sum is <=N/100, and Cauchy on radius 2 for their power series uses at most the original weight 4^j, hence <=exp(N/100)2^-j. Their triangular inverse norms are <= exp(N/100); all preceding Neumann and complementary estimates hold with A=N/100. For N>=5 this is stricter than the real-trace constants. In the small ranks the integrand phase is bounded by N sum |t_j|+|s_j| <=N²/100<pi/2. For t_j=(N/2)(z_j,R-i z_j,I), s_j=(N/2)(z_j,R+i z_j,I), it suffices to impose sum 4^j(|z_j,R|+|z_j,I|)<=1/100. Thus a jointly weighted zero-free domain and all-order normalized cumulants hold for arbitrary finite power families of **one** Haar holonomy.

A related shifted-determinant identity is [Böttcher–Widom, *Szegő via Jacobi*, Thm 1.3](https://arxiv.org/abs/math/0604009). The proof above uses only Jacobi, triangular inversion, and the classical zero-winding BO identity; it does not depend on importing an unproved shift asymptotic. These classical antecedents are credited; no claim of historical priority for the general Toeplitz machinery.

## 6. Sharp parameter boundary: the actual 2D GWW critical point

There is a genuine gauge shrinking-zero obstruction if one attempts uniformity over all **tilted** real plaquette couplings. In the 2D single-plaquette model the classical [Gross–Witten transition](https://doi.org/10.1103/PhysRevD.21.446) gives the large-N U(N) normalized real log partition function

    f(b)=b²/4, 0<=b<=1;
         b-(1/2)log b-3/4, b>=1,

in the exp(N b ReTr U) convention. This is not a new computation. The SU(N) version has the same leading real limit: Haar U(N) can be realized as exp(i theta)V with V Haar SU(N), theta independent uniform in [-pi/N,pi/N). This follows by disintegrating determinant and invariance under the SU(N) kernel. Since |ReTr(exp(i theta)V)-ReTr V|<=N |theta|<=pi, the real integrals differ by multiplicative factors between exp(-pi N|b|) and exp(pi N|b|), so normalized log difference is O(1/N).

Consider Z_N(1+z)/Z_N(1). If for infinitely many N this were zero-free on some common complex disk R, the normalized holomorphic log, vanishing at zero, has real part at most |z| since it is the mgf of a bounded normalized mark under a positive tilted law. Borel–Carathéodory gives local uniform boundedness on smaller disks, Montel produces an analytic subsequential limit. Its real restriction is f(1+x)-f(1) by the exact real leading limit for each sufficiently small real x. This function has a jump in its third derivative at x=0: f'''_-=0 and f'''_+=-1. Contradiction. Thus the closest tilted-source zeros approach zero as N grows (no specific rate claimed here). This is an actual positive 2D Wilson plaquette ensemble, and the planar disk theorem at b=0 cannot be extended uniformly across its critical point. It is not a refutation of 4D PPCC, whose UV band and stationary time quantifiers differ. Neither the commutator real-source question nor arbitrary interacting loop-word sources follow from the fundamental disk.
