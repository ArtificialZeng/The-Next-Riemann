#!/usr/bin/env python3
"""Optional exploratory numerical single-wall check (mpmath required).
Not counted as exact assertions and not a proof of the full Sol trace formula.
"""
import mpmath as mp
mp.mp.dps=65
print("k ; u (single-wall Neumann root) ; (u/u_leading-1)/k^2")
for k in map(mp.mpf,('0.20','0.15','0.10','0.075','0.05')):
    leading=4*mp.exp(-2*mp.euler-mp.pi/k)
    lv=mp.log(leading)
    def f(l):
        x=mp.exp(l/2)
        return mp.re(-x*(mp.besselk(1j*k-1,x)+mp.besselk(1j*k+1,x))/2)
    root=mp.findroot(f,(lv-mp.mpf('.03'),lv+mp.mpf('.03')))
    u=mp.exp(root)
    print(mp.nstr(k,5),mp.nstr(u,16),mp.nstr((u/leading-1)/k**2,16),sep=" ; ")
print("predicted first correction:",mp.nstr(2*mp.zeta(3)/3,16))
