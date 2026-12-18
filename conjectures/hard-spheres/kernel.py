"""Radial discretization of the two branching equations, independent of the sphere runs."""
import numpy as np
from math import pi, sqrt, log
from scipy.linalg import eig
from scipy.special import roots_legendre
from scipy.interpolate import PchipInterpolator, CubicSpline
from scipy.integrate import simpson, quad
import sys

def compute(n, cutoff, a, b, dt, left, right):
    speed = np.linspace(0,cutoff,n)
    mass = np.sqrt(2/pi)*speed**2*np.exp(-speed**2/2)
    mass[-1] *= 0.5
    mass /= mass.sum()
    x,wx=roots_legendre(a)
    y,wy=roots_legendre(b)
    # Outgoing relative velocity is uniform on the sphere, conditional on v,w.
    s=speed[:,None,None]**2
    t=speed[None,:,None]**2
    rel=np.sqrt(s+t-2*np.sqrt(s*t)*x)
    weight=pi*rel*(wx/2)*mass[None,:,None]
    power=((s+t)[...,None]+np.sqrt(np.maximum(0,(s+t)**2-4*s*t*x*x))[...,None]*y)/2
    u=np.minimum(np.sqrt(np.maximum(0,power))*(n-1)/cutoff,n-1)
    j=np.minimum(u.astype(int),n-2)
    frac=u-j
    ii=np.broadcast_to(np.arange(n)[:,None,None,None],j.shape)
    # Linearized first moment. The two tree generators must agree.
    nu=weight.sum(axis=(1,2))
    ww=weight.sum(axis=-1)
    coeff=weight[...,None]*(wy/2)
    gain=(np.bincount((ii*n+j).ravel(),weights=(2*coeff*(1-frac)).ravel(),minlength=n*n)
          +np.bincount((ii*n+j+1).ravel(),weights=(2*coeff*frac).ravel(),minlength=n*n)).reshape(n,n)
    L=gain+ww-np.diag(nu)
    assert np.max(abs(L@np.ones(n)-2*nu))<1e-10
    vals,vec=eig(L)
    k=np.argmax(vals.real)
    lam=vals[k].real
    h=vec[:,k].real
    h/=mass@h
    assert np.min(h)>0 and abs(vals[k].imag)<1e-10
    c=mass@(h*h)
    # Compute quadratic outgoing averages via a precomputed sparse matrix on node pairs.
    from scipy.sparse import coo_matrix
    jp=j[...,::-1]
    fp=frac[...,::-1]
    p=np.broadcast_to(np.arange(n*n).reshape(n,n,1,1),j.shape)
    Q=None
    for j1,f1 in [(j,1-frac),(j+1,frac)]:
        for j2,f2 in [(jp,1-fp),(jp+1,fp)]:
            R=coo_matrix(((coeff*f1*f2).ravel(),(p.ravel(),(j1*n+j2).ravel())),shape=(n*n,n*n)).tocsr()
            Q=R if Q is None else Q+R
    assert np.max(abs(Q@np.ones(n*n)-ww.ravel()))<1e-10
    # Solve for d=1-Laplace, avoiding cancellation near the entrance.
    def derivative(d,forward):
        out=(Q@np.outer(d,d).ravel()).reshape(n,n)
        if forward:
            # subtract d_w*(d_v'+d_w') then add d_w*d_v'*d_w'
            pair=(Q@(d[:,None]+d[None,:]).ravel()).reshape(n,n)-out
            return (L@d-out.sum(1)-pair@d)/lam
        return (L@d-out.sum(1)-d*(ww@d))/lam
    times=np.arange(-left,right+dt*.49,dt)
    def curve(forward):
        d=np.exp(-left)*h
        mean=np.empty(len(times)); mean[0]=mass@d
        for i in range(1,len(times)):
            k1=derivative(d,forward)
            k2=derivative(d+dt*k1/2,forward)
            k3=derivative(d+dt*k2/2,forward)
            k4=derivative(d+dt*k3,forward)
            d=d+dt*(k1+2*k2+2*k3+k4)/6
            mean[i]=mass@d
        assert np.all(np.diff(mean)>-1e-10)
        return mean
    backward=curve(False)
    crossings=PchipInterpolator(backward,times)([.2,.5,.8])
    center=crossings[1]+log(c)
    width=(crossings[2]-crossings[0])/lam
    print(f"grid n={n} vmax={cutoff} cosines={a}x{b} ds={dt} s=[{-left},{right}]")
    print(f"lambda={lam:.7f} c={c:.7f} mean_collision_rate={mass@nu:.7f} width={width:.7f} centered_median_many_seeds={center:.7f}",flush=True)
    interp=CubicSpline(speed,h)
    def average(lo,hi):
        def f(z): return z*z*np.exp(-z*z/2)
        return quad(lambda z:interp(z)*f(z),lo,hi)[0]/quad(f,lo,hi)[0]
    slow,fast=average(0.,1.),average(2.5,cutoff)
    print(f"slow={slow:.7f} fast={fast:.7f} delta={log(fast/slow)/lam:.7f}")
    forward=curve(True)
    # Frullani integral for E[-log A_m] on this quadrature window.
    for m in (1,16,32,64,128):
        signed=np.exp(2*m*np.log1p(-forward))-np.exp(-2*m*np.exp(times))
        shift=simpson(signed,x=times)
        print(f"m={m:2d} log_shift={shift:.7f} predicted_centered_mean_T50={center+shift:.7f} end_integrand={signed[-1]:.3g}")
    print("shape quantiles (s for 80%, 50%, 20% overlap)"," ".join(f"{v:.7f}" for v in crossings),flush=True)
if __name__ == "__main__":
    for params in [(25,7,8,10,.1,14,16),(41,8,12,16,.08,16,20),(57,8,16,22,.06,18,24)]:
        compute(*params)
        if 'quick' in sys.argv:break
