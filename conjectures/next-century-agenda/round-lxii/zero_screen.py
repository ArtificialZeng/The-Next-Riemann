#!/usr/bin/env python3
"""Exact integer histogram/CRT certificates; optional floating-point root diagnostics.
PolyPartition sums z^{sum((omega(|P(n)|)-1))}/X over X<=n<2X, omega distinct.
The computed polynomials are EXACT; root approximations are explicitly not proofs.
"""
import argparse
import collections
from fractions import Fraction
from functools import reduce
import json
import math
from pathlib import Path
import random
import sys


def primes_to(N):
    flags = bytearray(b'\x01') * (N + 1)
    flags[:2] = b'\0\0'
    for p in range(2, math.isqrt(N) + 1):
        if flags[p]:
            start = p*p
            flags[start:N+1:p] = b'\0' * ((N-start)//p+1)
    return [p for p in range(2,N+1) if flags[p]]


def omega_sieve(N, primes):
    factors=bytearray(N+1)
    for p in primes:
        if p>N: break
        for n in range(p,N+1,p):
            factors[n] += 1
    return factors


def omega_trial(n, primes):
    """Independent exact distinct-factor count."""
    if n<2: return 0
    w=0
    for p in primes:
        if p*p>n: break
        if n%p==0:
            w+=1
            while n%p==0:
                n//=p
    return w+(n>1)


def omega_quadratic(U, primes):
    """Compute omega(n^2+1), 0<=n<=U, by exact residue-class factor sieve.
    As sqrt(U^2+1)<U+1, any residual >1 after stripping every p<=U is prime.
    """
    v=[n*n+1 for n in range(U+1)]
    w=bytearray(U+1)
    for p in primes:
        if p>U: break
        if p==2:
            roots=(1,)
        elif p%4==3:
            continue
        else:
            g=2
            while pow(g,(p-1)//2,p)!=p-1: g+=1
            r=pow(g,(p-1)//4,p)
            assert (r*r+1)%p==0 and r!=0 and r!=p-r
            roots=(r,p-r)
        for r in roots:
            for n in range(r,U+1,p):
                assert v[n]%p==0
                w[n]+=1
                while v[n]%p==0:
                    v[n]//=p
    for i,t in enumerate(v):
        if t>1:w[i]+=1
    return w


def crt(residues, moduli):
    x=0; D=1
    for r,m in zip(residues,moduli):
        assert math.gcd(D,m)==1
        x += D*((r-x)*pow(D,-1,m)%m)
        D *= m
        assert 0<=x<D
    assert all(x%m==r%m for r,m in zip(residues,moduli))
    return x,D


def high_cover(r):
    p=primes_to(r+1)
    assert p[-1]==r+1
    D=math.prod(p)
    shifts=[crt([1+j%(q-1) for q in p],p)[0] for j in range(r)]
    assert len(set(shifts))==r and min(shifts)>0
    for q in p:
        # Allowed residue is precisely n=0; all others hit at least one form.
        forbidden={(-s)%q for s in shifts}
        assert forbidden==set(range(1,q))
    # q>r+1 => r forbidden residues cannot cover q classes.
    return p,D,shifts


def finite_hole(X):
    # One admissible monic affine polynomial P(n)=n+A with exact finite hole.
    pp=primes_to(100+50*X)[:2*X]
    assert len(pp)==2*X
    assert all(all(p % d for d in range(2, math.isqrt(p)+1)) for p in pp)
    moduli=[pp[2*j]*pp[2*j+1] for j in range(X)]
    A,D=crt([-n for n in range(X,2*X)],moduli)
    if A==0:A=D
    assert A>0
    for j,n in enumerate(range(X,2*X)):
        assert (n+A)%pp[2*j]==0
        assert (n+A)%pp[2*j+1]==0
        assert pp[2*j]!=pp[2*j+1]
    return {'X':X,'A':str(A),'modulus':str(D),'prime_pairs':list(zip(pp[::2],pp[1::2]))}


def histogram(exponents, X):
    c=collections.Counter(exponents)
    out=[c[i] for i in range(max(c)+1)]
    assert sum(out)==X and min(out)>=0 and out[-1]>0
    return out


def polyval_int_fraction(c,x):
    # Fraction Horner evaluation exact, no float.
    v=Fraction(0)
    for y in reversed(c):v=v*x+y
    return v


def dist_segment(z):
    z=complex(z)
    t=min(1.,max(0.,z.real))
    return abs(z-complex(t,0.))


def root_diagnostic(c):
    if c[0]==0:
        return {'distance':0.,'root':[0.,0.],'normalized_residual':0.,'exact':'root at 0'}
    if len(c)==1:
        return {'distance':None,'root':None,'normalized_residual':None,'exact':'nonzero constant'}
    import numpy as np
    zr=np.polynomial.polynomial.polyroots(np.asarray(c,dtype=float)/max(c))
    zz=min(zr,key=dist_segment)
    if not np.isfinite(zz):
        raise ArithmeticError('non-finite companion eigenvalue')
    residual=abs(np.polynomial.polynomial.polyval(zz,np.asarray(c,dtype=float)))
    norm=sum(v*abs(zz)**i for i,v in enumerate(c))
    # Retry one approximate nearest root with higher precision Newton, never claim
    # exhaustive root isolation; record the refined candidate and residual.
    import mpmath as mp
    mp.mp.dps=70
    root=mp.mpc(float(zz.real),float(zz.imag))
    dc=[j*c[j] for j in range(1,len(c))]
    try:
        root=mp.findroot(lambda z:mp.polyval(list(reversed(c)),z),root,
                         df=lambda z:mp.polyval(list(reversed(dc)),z),
                         maxsteps=100,verify=True)
        rr=mp.polyval(list(reversed(c)),root)
        rd=abs(rr)/sum(v*abs(root)**i for i,v in enumerate(c))
        refined=complex(root)
        if abs(refined-complex(zz))<1e-5*(1+abs(zz)):
            zz=refined
            residual=float(rd)
            norm=1.
    except (ValueError,ZeroDivisionError):
        pass
    result={'distance':dist_segment(zz),'root':[float(zz.real),float(zz.imag)],
            'normalized_residual':float(residual/norm),'exact':None}
    # Exact sign certificate for selected negative real candidate. A verified
    # sign bracket proves a negative real zero exists, not that it is nearest.
    if zz.real < 0 and abs(zz.imag)<1e-9:
        D=10**10
        m=math.floor(zz.real*D)
        lo=Fraction(m-1,D); hi=Fraction(m+2,D)
        plo=polyval_int_fraction(c,lo); phi=polyval_int_fraction(c,hi)
        if plo*phi<=0:
            result['exact']={'negative_real_bracket':[str(lo),str(hi)],
                             'signs':[(plo>0)-(plo<0),(phi>0)-(phi<0)]}
    return result


def write_svg(data, file):
    """Small deterministic SVG: approximate positive distances, exact zero lanes."""
    import html
    runs=data['runs']
    families=list(dict.fromkeys(r['family'] for r in runs))
    colors=['#1264a3','#eb8011','#269169','#b94750','#6b4c9e','#604322','#cc5098']
    lo=min(math.log2(r['X']) for r in runs); hi=max(math.log2(r['X']) for r in runs)
    ypos=lambda d: 58+(math.log10(2)-math.log10(d))/(math.log10(2)-math.log10(.01))*300
    xpos=lambda X: 80+(math.log2(X)-lo)/max(1,hi-lo)*640
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="940" height="470" viewBox="0 0 940 470">',
        '<rect width="940" height="470" fill="#fff"/>',
        '<text x="80" y="26" font-family="sans-serif" font-size="17" font-weight="bold">PolyPartition: distance from computed nearest root to [0,1]</text>',
        '<text x="80" y="44" font-family="sans-serif" font-size="11">Positive points = numerical diagnostics; separate zero lane = exact c₀=0</text>']
    for d in (.01,.03,.1,.3,1,2):
        y=ypos(d); out += [f'<line x1="80" y1="{y:.2f}" x2="720" y2="{y:.2f}" stroke="#ddd"/>',
            f'<text x="70" y="{y+4:.2f}" text-anchor="end" font-family="sans-serif" font-size="10">{d:g}</text>']
    for j in range(int(lo),int(hi)+1,2):
        x=xpos(2**j); out += [f'<line x1="{x:.2f}" y1="58" x2="{x:.2f}" y2="410" stroke="#eee"/>',
            f'<text x="{x:.2f}" y="438" text-anchor="middle" font-family="sans-serif" font-size="10">{j}</text>']
    out += ['<line x1="80" y1="372" x2="720" y2="372" stroke="#333"/>',
        '<text x="70" y="398" text-anchor="end" font-family="sans-serif" font-size="10">exact 0</text>',
        '<text x="400" y="453" text-anchor="middle" font-family="sans-serif" font-size="12">log₂ X</text>']
    for idx,name in enumerate(families):
        color=colors[idx]; rows=[r for r in runs if r['family']==name]
        seq=[]
        def flush():
            if seq:
                out.append('<polyline fill="none" stroke="%s" stroke-width="1.4" points="%s"/>' %
                           (color,' '.join(f'{x:.2f},{y:.2f}' for x,y in seq)))
                seq.clear()
        for r in rows:
            d=r['root_diagnostic']['distance']; x=xpos(r['X'])
            if r['c0']==0:
                flush(); y=380+idx*5
                out.append(f'<rect x="{x-2:.2f}" y="{y-2:.2f}" width="4" height="4" fill="{color}"/>')
            elif d is not None:
                y=ypos(d); seq.append((x,y))
                out.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="2.4" fill="{color}"/>')
            else: flush()
        flush()
        y=70+27*idx
        out += [f'<line x1="745" y1="{y}" x2="767" y2="{y}" stroke="{color}" stroke-width="2.5"/>',
            f'<text x="774" y="{y+4}" font-family="sans-serif" font-size="12">{html.escape(name)}</text>']
    out.append('</svg>')
    file.write_text('\n'.join(out)+'\n')

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--min-power',type=int,default=4)
    ap.add_argument('--max-power',type=int,default=20)
    ap.add_argument('--output',type=Path,default=Path(__file__).with_name('screen.json'))
    ap.add_argument('--svg-output',type=Path,default=None,help='optional plot path')
    ap.add_argument('--no-roots',action='store_true',
                    help='standard library exact checks only; skip NumPy/mpmath')
    args=ap.parse_args()
    assert 2<=args.min_power<=args.max_power<=21
    Xmax=1<<args.max_power; U=2*Xmax+2
    crt_fams={r:high_cover(r) for r in (4,6,10,16)}
    maxshift=max(max(shifts) for _,_,shifts in crt_fams.values())
    bound=U+maxshift
    primes=primes_to(bound)
    w=omega_sieve(bound,primes)
    wq=omega_quadratic(U,primes)
    # Independent complete small cross-check and reproducible random exact checks.
    rng=random.Random(20261230)
    check_points=list(range(2,min(1000,U)))+[rng.randrange(2,U) for _ in range(128)]
    for n in check_points:
        assert w[n]==omega_trial(n,primes)
        assert wq[n]==omega_trial(n*n+1,primes)
    data={'model':'sum distinct omega-minus-one over [X,2X)',
          'factor_cross_checks':len(check_points)*2,'high_cover_families':{},
          'finite_holes':[finite_hole(X) for X in (4,16,64,256)],'runs':[]}
    for r,(p,D,shifts) in crt_fams.items():
        data['high_cover_families'][str(r)]={'primes':p,'primorial':D,'shifts':shifts}
    all_fams={
        'X':lambda n:w[n]-1,
        'X,X+2':lambda n:w[n]+w[n+2]-2,
        'X^2+1':lambda n:wq[n]-1,
        **{f'CRT-{r}':(lambda n,shifts=shifts:sum(w[n+a]-1 for a in shifts))
            for r,(_,_,shifts) in crt_fams.items()}
    }
    for name,exponent in all_fams.items():
        for p in range(args.min_power,args.max_power+1):
            X=1<<p
            c=histogram((exponent(n) for n in range(X,2*X)),X)
            info={'family':name,'X':X,'degree':len(c)-1,'c0':c[0],'coefficients':c}
            if not args.no_roots:
                info['root_diagnostic']=root_diagnostic(c)
            if name.startswith('CRT-'):
                _,D,_=crt_fams[int(name[4:])]
                info['small_prime_survivors']=(2*X-1)//D-(X-1)//D
            if name=='CRT-4' and X==8192:
                assert c==[2,72,267,585,1039,1255,1130,1163,1219,954,413,84,9]
                lo,hi=Fraction(-1,32),Fraction(-1,33)
                vlo,vhi=polyval_int_fraction(c,lo),polyval_int_fraction(c,hi)
                assert vlo<0<vhi
                info['exact_near_zero_bracket']={'lo':str(lo),'hi':str(hi),
                    'unscaled_polynomial_values':[str(vlo),str(vhi)]}
            if name=='CRT-6' and X==524288:
                assert c==[1,50,307,1614,5053,11433,21072,32077,43397,50605,
                    51552,47827,44088,45519,50258,49321,38090,21241,8328,2075,347,32,1]
                lo,hi=Fraction(-1,43),Fraction(-1,44)
                vlo,vhi=polyval_int_fraction(c,lo),polyval_int_fraction(c,hi)
                assert vlo<0<vhi
                info['exact_near_zero_bracket']={'lo':str(lo),'hi':str(hi),
                    'unscaled_polynomial_values':[str(vlo),str(vhi)]}
            data['runs'].append(info)
            print(name, X, 'deg',len(c)-1,'c0',c[0],
                    'dist',info.get('root_diagnostic',{}).get('distance'),flush=True)
    args.output.write_text(json.dumps(data,indent=2)+'\n')
    if args.svg_output is not None:
        if args.no_roots: raise ValueError('--svg-output requires root diagnostics')
        write_svg(data,args.svg_output)
    print('Exact histogram and CRT certificates PASS;',len(data['runs']),'polynomials;',
          data['factor_cross_checks'],'independent factor count comparisons.')

if __name__=='__main__':main()
