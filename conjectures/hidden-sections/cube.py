"""Interval certificate for two predictions of 07. See cube.md for tails."""
import flint
from flint import arb, acb, ctx
ctx.prec = 200
rt = arb(2).sqrt()
norm = (2*arb.pi()).sqrt()
print("python-flint", flint.__version__, "bits", ctx.prec)

def quad(b, order):
    # Meromorphic function. A denominator ball containing zero returns
    # a non-finite value, so acb.integral subdivides the integration path.
    def fun(y, analytic):
        a,c = y-b,y+b
        pa,pc = (-a*a/2).exp()/norm,(-c*c/2).exp()/norm
        p0 = ((a/rt).erfc()-(c/rt).erfc())/2
        p1 = pa-pc
        if order == 1:
            return p1*p1/(b*p0)
        p2 = a*pa-c*pc+p0
        p3 = a*a*pa-c*c*pc+2*p1
        p4 = a*a*a*pa-c*c*c*pc+3*p2
        return (2*p4-8*p3*p1/p0+6*p2*p2/p0)/b
    v = acb.integral(fun,0,12,abs_tol=arb("1e-24"),rel_tol=arb("1e-24"))
    assert v.is_finite() and v.imag.contains(0)
    return v.real

lo = arb(17795366702639036)/10**16
hi = arb(17795366702639040)/10**16
eps = arb("1e-20")
for i,b in enumerate([lo,hi]):
    delta = quad(b,1)-arb(1)/2
    print("truncated J(b)-1/2 at", b.str(18),delta.str(5))
    if i == 0:
        assert delta > 0
    else:
        assert delta+eps < 0
# Endpoint fourth moment, with Lipschitz bound in cube.md to get the root.
g0,g1 = lo*lo/3, hi*hi/3
assert 1/(2*g1) > arb("0.47367163168043")
assert 1/(2*g0) < arb("0.47367163168044")
four = quad(lo,4)/g0**2
err = 1000*(hi-lo)+eps
assert four-err > arb("2.801774117216")
assert four+err < arb("2.801774117218")
print("truncated fourth moment at lower endpoint",four.str(17))
print("error allowance for shifting to the exact root", err.str(5))
print("certified predicted trace per dimension in (0.47367163168043, 0.47367163168044)")
print("certified predicted fourth moment in (2.801774117216, 2.801774117218)")
