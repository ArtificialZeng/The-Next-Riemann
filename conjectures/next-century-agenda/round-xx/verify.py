#!/usr/bin/env python3
"""Exact algebraic checks, not a proof of CCNR or of classical cycle existence."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import isqrt, comb, factorial
import sympy as sp

count = Counter()
def check(label, claim):
    assert bool(claim), label
    count[label] += 1

x,t,u=sp.symbols('x t u')
f=x**4-10*t**2*x**2+16*x+9*t**4+11
check('quartic discriminant',sp.expand(sp.discriminant(f,x)-256*(2304*t**12-352*t**8-8960*t**6-2783*t**4-15840*t**2-5581))==0)
for p,expected in [(3,[4]),(5,[1,3])]:
    factors=sp.factor_list(x**4+16*x+11, modulus=p)[1]
    check('Frobenius cycle types',sorted(sp.degree(g) for g,e in factors for _ in range(e))==expected)
for n in range(15,1501,15):
    vals=[int(f.subs({x:a*n,t:n})) for a in (-4,-2,0,2,4)]
    check('four real intervals',all((v>0)==(i%2==0) for i,v in enumerate(vals)))
    S=sp.Matrix([[sp.rem(x**(i+j),f.subs(t,n),x).coeff(x,3) for j in range(4)] for i in range(4)])
    expected=sp.Matrix([[0,0,0,1],[0,0,1,0],[0,1,0,10*n*n],[1,0,10*n*n,-16]])
    check('codifferent matrix',S==expected)
    check('principal trace form',S.det()==1)
    C=sp.Matrix.hstack(sp.eye(4)[:,0],sp.eye(4)[:,1],sp.Matrix([8,-10*n*n,0,1]),sp.eye(4)[:,2])
    check('integral hyperbolic splitting',abs(C.det())==1 and C.T*S*C==sp.BlockMatrix([[sp.zeros(2),sp.eye(2)],[sp.eye(2),sp.zeros(2)]]).as_explicit())

signs=list(set(permutations((1,1,-1,-1))))
check('balanced type rank',sp.Matrix(signs).rank()==3)
weights=[tuple((1 if j==i else 0)*a for j in range(4)) for i in range(4) for a in (-1,1)]
def invariant(w): return len(set(w))==1
def add(*ws): return tuple(map(sum,zip(*ws)))
for i,j in product(range(8),repeat=2):
    if i!=j: check('divisor weights',invariant(add(weights[i],weights[j]))==(i//2==j//2))
for i,j in product(range(8),repeat=2):
    if i!=j: check('eight distinct Hodge weights',not invariant(add(weights[i],tuple(-a for a in weights[j]))))
check('exceptional determinant weight',invariant((1,1,1,1)))

# Exterior algebra over exact complex/symbolic coefficients.
def plus(*forms):
    out={}
    for a in forms:
        for k,v in a.items(): out[k]=out.get(k,0)+v
    return {k:sp.expand(v) for k,v in out.items() if sp.expand(v)!=0}
def scale(a,c): return {k:sp.expand(v*c) for k,v in a.items() if sp.expand(v*c)!=0}
def wedge(a,b):
    out={}
    for i,v in a.items():
        for j,w in b.items():
            if set(i)&set(j): continue
            key=tuple(sorted(i+j)); sign=(-1)**sum(p>q for p in i for q in j)
            out[key]=out.get(key,0)+sign*v*w
    return {k:sp.expand(v) for k,v in out.items() if sp.expand(v)!=0}
def poww(a,n):
    z={():1}
    for _ in range(n): z=wedge(z,a)
    return z
def e(i): return {(i,):1}
vol=tuple(range(8))
for d in range(1,61):
    # split eta by parity; use integer coefficients and ordered u,v slots
    A={}; B={}
    for bits in product((0,1),repeat=4):
        k=sum(bits); idx=tuple(2*j+b for j,b in enumerate(bits))
        (A if k%2==0 else B)[idx]=(-d)**(k//2)
    check('saturated Weil lattice',A[(0,2,4,6)]==1 and B[(1,2,4,6)]==1)
    check('Weil real norm square',wedge(A,A)=={vol:8*d*d})
    check('Weil imaginary norm square',wedge(B,B)=={vol:8*d})
    check('Weil orthogonal',not wedge(A,B))
    theta=plus(*(wedge(e(2*j),e(2*j+1)) for j in range(4)))
    check('primitive real',not wedge(theta,A))
    check('primitive imaginary',not wedge(theta,B))
theta1=plus(wedge(e(0),e(1)),wedge(e(2),e(3)))
theta2=plus(wedge(e(4),e(5)),wedge(e(6),e(7)))
sig=plus(*(wedge(e(i),e(i+5)) for i in (0,2)),*(wedge(e(i+4),e(i+1)) for i in (0,2)))
th=plus(theta1,theta2)
real=scale(plus(poww(plus(theta1,scale(theta2,-1)),2),scale(poww(sig,2),-1)),F(1,2))
c=plus(scale(wedge(theta1,theta2),4),scale(poww(plus(th,scale(sig,-1)),2),F(1,2)),scale(poww(plus(th,sig),2),F(1,2)))
check('plane cycle identity',c==plus(scale(poww(th,2),2),scale(real,-2)))
check('plane degree',wedge(c,poww(th,2))[vol]==48)
check('theta volume',poww(th,4)[vol]==24)
# rational unitary transform
I=sp.I
g=sp.diag(1+I,1/(1-I),1,1)
U=sp.diag(1,1,1,1); U[0,0]=U[1,1]=U[2,2]=U[3,3]=0; U[0,1]=U[1,0]=U[2,3]=U[3,2]=1
check('unitary transform',sp.simplify(g.conjugate().T*U*g-U)==sp.zeros(4))
check('determinant phase',sp.simplify(g.det())==I)
check('integer Gaussian clearing',all(sp.re(sp.expand(2*z)).is_integer and sp.im(sp.expand(2*z)).is_integer for z in g))
check('degree scale',4**4//4**2==16)
for a,b in product(range(-30,31),repeat=2):
    degree=1536*(abs(a)+abs(b))
    check('common-m Weil certificate bound',degree**2 <= (32*24)**2*8*(a*a+b*b))

# Exact cusp cost: integer a,b with ab>=ell and minimal trace.
for ell in range(1,2501):
    s=isqrt(4*ell)+(isqrt(4*ell)**2<4*ell)
    a=s//2; b=s-a
    check('PSD trace certificate',a*b>=ell)
    check('sharp smaller trace infeasible',((s-1)//2)*((s-1)-(s-1)//2)<ell)
    check('linear cost bound', (2*s)**2<=32*(2*ell))
# Reduced tensor Gram lower bound: rational normalized Gram in rank two.
for r,s in product((F(i,20) for i in range(-10,11)),repeat=2):
    # test eigenvalues using the +/- eigenvectors of each factor
    for a,b in product((-1,1),repeat=2):
        check('tensor Gram eigenvalue', (1+a*r)*(1+b*s)>=F(1,4))
    for av in product((-2,-1,0,1,2),repeat=4):
        R=((1,r),(r,1)); S=((1,s),(s,1))
        norm=sum(av[2*i+j]*av[2*k+l]*R[i][k]*S[j][l] for i,j,k,l in product(range(2),repeat=4))
        check('reduced tensor weighted l1',sum(map(abs,av))**2<=16*norm)
for a,b,p in product(range(1,11),range(1,11),range(0,11)):
    if p<=a: check('product cusp binomial degree',comb(a+b-p,b)*factorial(b)*factorial(a-p)==factorial(a+b-p))

# Fourier triad: streamfunction coefficients exact.
waves={(1,0):1,(-1,0):1,(1,1):1,(-1,-1):1,(2,1):1,(-2,-1):1}
def norm2(k):return sum(z*z for z in k)
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
for sign in (-1,1):
    u={k:sign*v for k,v in waves.items()}
    dot={}
    for p,q in product(u,repeat=2):
        k=tuple(a+b for a,b in zip(p,q))
        dot[k]=dot.get(k,0)-cross(p,q)*norm2(q)*u[p]*u[q]
    k=(2,1); w=-norm2(k)*u[k]
    check('exact Euler vorticity derivative',dot[k]==-1)
    check('opposite high mode transfer',F(2*w*dot[k],norm2(k))==2*sign)
    for nu in (F(0),F(1,10),F(1),F(7,4)):
        check('exact NS shell derivative',F(2*w*(dot[k]-nu*norm2(k)*w),norm2(k))==2*sign-50*nu)
for k,v in sorted(count.items()): print(f'{k}: {v} exact assertions')
print(f'PASS: {sum(count.values())} exact supporting assertions; no finite verification of any open conjecture.')
