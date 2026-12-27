# Seventh-track early kill: nonlinear phase-blind spectral closure

Round XX does not nominate a seventh independent hypothesis. The main effort is the exceptional-cycle/cusp research; this compact audit prevents a false positive in a separate field.

## A sharp exact obstruction

For smooth periodic Euler or Navier–Stokes on the \(2\pi\)-torus, a positive spectral statistic that retains magnitudes but discards relative phases cannot determine the *signed* instantaneous nonlinear energy transfer, even when all Fourier helicity contributions and the pointwise speed and vorticity magnitudes are retained.

Take the streamfunction
\[
 \psi=2\cos x+2\cos(x+y)+2\cos(2x+y),\qquad u_0=(-\partial_y\psi,\partial_x\psi,0).
\]
Use normalized torus measure, energy 1/2||u||², and Fourier indices \(p=(1,0)\), \(q=(1,1)\), \(k=p+q=(2,1)\). The six streamfunction coefficients at ±p,±q,±k are 1. Vorticity is \(\omega=\Delta\psi\). Its Euler nonlinear derivative at k comes only from the ordered terms p,q and q,p:
\[
 \dot\omega_k=-(p^\perp\cdot q)(|q|^2-|p|^2)=-1,\qquad \omega_k=-5.
\]
Indeed insert the Fourier multipliers \(i p^\perp\) and \(i q\) into −u·∇ω. Thus the energy of the ±k pair is \(|\omega_k|^2/|k|^2=5\) and its nonlinear derivative is 2. At cutoff |ξ|>3/2 only ±k have initial nonzero high-shell amplitudes. All other high modes contribute zero to the initial energy derivative.

Add \(b=\epsilon(\cos z,\sin z,0)\) for any nonzero real ε; curl b=−b. This gives dependence on all three coordinates and total helicity −ε² (the cross integrals vanish), not a claim to fully three-directional particle transport. Cross terms have nonzero z-frequency and cannot contribute to the derivative at ±k; b alone has no nonlinear term. So \(u=u_0+b\) and −u have identical complete Fourier energy spectra, Fourier helicity spectra, pointwise |u| and |curl u|, but nonlinear high-shell derivatives respectively +2 and −2. The nonlinearity is quadratic under sign reversal; the energy derivative pairs it with the field and thus changes sign. For NS of viscosity ν the exact two initial high-shell energy derivatives are
\[
 \boxed{\quad 2-50\nu,\qquad -2-50\nu.\quad}
\]
Viscous decay of the ±k pair has rate 2ν|k|² times its energy. These are derivatives for genuine smooth local solutions (classical local existence for smooth periodic data). This refutes exact signed spectral closure based only on those simultaneous observables; it does not refute phase-insensitive inequalities for regularity or flux magnitude, nor prove any singularity. Triad phases are a classical theme of turbulence; this is an explicit compact obstruction, not priority for that theme.

## Admission decision and literature

A positivity-only automorphic candidate also fails admission: finite Toeplitz positivity of the local reciprocal Satake multiset is exactly the temperedness equivalence audited in Round XIX. Averaged prime or local positivity statistics do not by themselves give functorial global analytic control. Current literature search includes the [2026 ICM unramified Arthur/Ramanujan report](https://epubs.siam.org/doi/full/10.1137/25M1810763) and [October 2026 exceptional-group ramified temperedness manuscript](https://github.com/openai/math/tree/main/preprints/Temperedness-at-ramified-places-for-globally-generic-exceptional-groups-October-5-2026); these are not load-bearing proofs here. The phase-sensitive triad literature includes [2025–26 Phys. Rev. Fluids work](https://journals.aps.org/prfluids/abstract/10.1103/t3yp-69st); the elementary calculation above is self-contained. No new conjecture is admitted because the obvious local spectral candidates are reformulations or lose nonlinear coupling. No quantum-PCP or millennium-resolution claim.
