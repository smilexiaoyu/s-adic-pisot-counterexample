"""Independent numerical checks for the paper. No Lean imports or network use.
Run with Python 3 and mpmath. These are finite tests, not a proof.
"""
from mpmath import mp

mp.dps = 320
phi = (1 + mp.sqrt(5)) / 2
lam = 1 + phi
H = 10

def mul(x, y):
    return tuple(tuple(sum(x[i][k]*y[k][j] for k in range(2)) for j in range(2)) for i in range(2))

def matrix(n):
    acc = ((1,0),(0,1))
    b = ((2,1),(1,1))
    while n:
        if n & 1:
            acc = mul(acc, b)
        b = mul(b, b)
        n //= 2
    return acc

def stage(j):
    d = []
    for i in range(j):
        d = d + [sum(d)+H-i] + d
    return d

def heights(d):
    a = matrix(sum(d))
    return tuple(sum(col) for col in zip(*a))

def check_digits():
    # Actual rank offsets in four successive central insertions.
    for x in [mp.mpf('3.25'), mp.mpf('3.5'), mp.mpf('3.75')]:
        for y in (x, x-lam):
            remainder, skipped_a, skipped_b, pos = y,0,0,0
            for j in range(4):
                d = stage(j)
                n = sum(d)
                k = n+H-j
                p = int(mp.floor(remainder * lam**n))
                assert 0 <= p < matrix(k)[0][0]
                a = matrix(n)
                skipped_a += p*a[0][0]
                skipped_b += p*a[1][0]
                pos += p*heights(d)[0]
                assert pos == skipped_a + skipped_b
                remainder -= p * lam**(-n)
                assert 0 <= remainder < lam**(-n)
                assert abs(y - (skipped_a - phi*skipped_b) - remainder) < mp.mpf('1e-85')
            print("target",mp.nstr(y,12),"residual",mp.nstr(remainder,5))

def phase(x):
    return mp.exp(-2*mp.pi*mp.j*mp.frac(x))

def geom(x, r):
    return (1-phase(x*r))/(1-phase(x))

def parent_bound(m):
    j=1
    while 2*m > lam**sum(stage(j)):
        j += 1
    d = stage(j)
    ks = d + [sum(d)+H-j]
    g = (mp.mpc(1),mp.mpc(0))
    h = (1,1)
    for k in ks:
        a = matrix(k)
        x,y = (m*t/lam for t in h)
        g = tuple(g[0]*geom(x,a[0][c]) + phase(x*a[0][c])*g[1]*geom(y,a[1][c]) for c in range(2))
        h = tuple(h[0]*a[0][c]+h[1]*a[1][c] for c in range(2))
    assert h == heights(ks)
    bound = lam**(4-H)*mp.mpf(m)**(-mp.mpf(3)/4)
    actual = max(abs(g[i])/h[i] for i in range(2))
    assert actual <= bound
    print("harmonic",m,"j",j,"parent_max",mp.nstr(actual,7),"bound",mp.nstr(bound,7))

if __name__ == "__main__":
    d=stage(6)
    assert d[:7] == [10,19,10,47,10,19,10]
    assert matrix(10) == ((10946,6765),(6765,4181))
    for j in range(6):
        starts=stage(j)
        N=sum(starts)
        k=N+H-j
        assert d[len(starts)] == k
        assert stage(j+1) == starts + [k] + starts
        a=matrix(k)
        assert a[0][0]*a[1][1]-a[1][0]*a[0][1]==1
        assert min(map(min,a)) >= lam**(k-2)
        print("stage",j,"level",len(starts),"N",N,"k",k)
    check_digits()
    for m in (1,2,3,5,11,100,7563,7564,10000,10**8,10**12):
        parent_bound(m)
    print("variance",mp.nstr(phi/lam**2,18))
    print("nonconstant point contribution at most",mp.nstr(6*lam**(-12),18))
    print("distance squared at least",mp.nstr(phi/lam**2-6*lam**(-12),18))
