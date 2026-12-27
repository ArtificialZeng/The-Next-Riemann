# Density-one is not a bridge into the prime-twist corner

**Scope:** unconditional arithmetic countermodel and elementary conditional analytic transfer. The countermodel is not a rank distribution of any specified elliptic curve; no claim against Goldfeld. The complex ratio mechanism is close to UFZT and is not an independent flagship.

Fix M≥1 and gcd(a,M)=1. For integer X define the squarefree integer polynomial with the prime corner at z=0:

    P_X(z)=Σ_{2≤n≤X, μ²(n)=1, n≡a mod M} z^{ω(n)−1}.

Classical Selberg–Delange in a fixed progression gives a locally uniform expansion for z in a complex neighborhood of [0,1]:

    P_X(z)=X(log X)^{z−1}(C_M(z)+o(1)),
    C_M(z)= [φ(M)Γ(z+1)]^{-1} ∏_{p∤M}(1+z/p)(1−1/p)^z ∏_{p|M}(1−1/p)^z.

To see the normalization, use character orthogonality and the Euler product of ∑ μ²(n) z^{ω(n)} χ(n)n^{-s}; the principal term has ζ(s)^z, with analytic Euler remainder at s=1 and finite bad-prime factors. Nonprincipal terms have no pole at 1. The classical parameter-uniform expansion with error sufficient near z=0 permits division by z after subtracting n=1: the resulting analytic error vanishes at zero before division, and Cauchy estimates on a slightly larger disk bound the divided error. The real leading factor is positive on [0,1], including C_M(0)=1/φ(M); hence P_X eventually has a fixed zero-free tube there. This application uses standard fixed-modulus Selberg–Delange and the prime number theorem in progressions; the root-sign constraint in an actual twist family can be built into a suitable fixed progression, but no rank input is assumed.

Delete all primes: G_X(z)=P_X(z)−P_X(0). Then G_X(1)/P_X(1)→1, and for every fixed real z>0 in the expansion region G_X(z)/P_X(z)→1. Nevertheless G_X(0)=0 exactly, and for small fixed δ>0,

    |G_X(−δ)/P_X(−δ)|=(log X)^{δ+o(1)}.

At z=u/loglog X the expansion gives G_X(z)/P_X(0)→e^u−1 locally uniformly; for every fixed nonzero integer k, Hurwitz gives zeros z=(2πik+o(1))/loglog X. Thus an actual arithmetic subfamily of density one that has essentially unchanged fixed positive-activity pressure can miss the entire prime corner. Any proof using just full-family density-one minimal analytic rank (including recent announcements) instead of a complex relative bound has a gap.

## A precise conditional transfer

For any subfamily (e.g. twists of a fixed E with minimum analytic rank according to the prescribed sign), let G_X be the corresponding nonnegative-coefficient polynomial supported on terms of P_X. If the ratio R_X=G_X/P_X is holomorphic on a connected fixed tube about [0,1], R_X(1)→1, and for every compact K in that tube sup_K |R_X|≤1+o(1), Montel gives subsequential analytic limits with |R|≤1 and R(1)=1. The maximum modulus principle forces R≡1. Then R_X(0)→1: a density-one prime-corner theorem follows under this genuinely stronger complex domination. Numerator nonvanishing is unnecessary here.

A weaker conditional statement: if R_X is additionally zero-free on a simply connected fixed tube, R_X(1)≥c>0, and sup_K |R_X|≤exp(o(loglog X)), apply the logarithmic normal-family argument to log R_X/loglog X, taking the real branch at 1. The real parts of all limits are ≤0 and the value at 1 is 0, so the maximum principle and the normalization force the limit zero. R_X(0)=(log X)^{o(1)} and the prime count has order X(log X)^{−1+o(1)}. The deleted-prime model explicitly violates both domination hypotheses. Neither bound follows from a positive-real density or the ordinary real pressure.

This is a useful distinct *ratio* diagnostic (and the first theorem avoids any zero-free numerator assumption), not a demonstrated new independent century conjecture about minimal ranks. No unconditional prime-twist Goldfeld claim is made. For actual twist families, proving such a density or complex ratio from the central L-values/derivatives would require nontrivial arithmetic input and careful separation of analytic rank from algebraic rank; a BSD inference is not automatic.
