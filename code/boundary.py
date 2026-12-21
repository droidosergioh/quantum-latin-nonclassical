#!/usr/bin/env python3
"""Check the real-root estimates by integer arithmetic on their scalar hypotheses.

No arrays or constructions are involved. For each c,n the extremal integer
t is found under the two numerical hypotheses alone. This is a stress test,
not the proof of the bound.
"""
def require(test,*data):
    if not test:
        raise ArithmeticError(data)


def cube_bounds(x):
    # Return floor and ceiling. All x below are strictly positive.
    lo,hi=0,1<<((x.bit_length()+2)//3)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**3<=x:
            lo=m
        else:
            hi=m
    require(lo**3<=x<hi**3,'cube',x)
    return lo,lo if lo**3==x else hi


def maximum(c,n):
    def ok(t):
        b=n-t
        return b>2 and c*t*t <= (b+c-1)*(b-2)**2
    # The left side increases and the right side decreases for t in [0,n-3].
    low,high=0,n-2
    while low+1<high:
        m=(low+high)//2
        if ok(m):
            low=m
        else:
            high=m
    require(ok(low) and not ok(high),'extremum',c,n)
    return low


def main():
    scale=1<<40
    orders=list(range(4,10001))+[2**i+j for i in (15,23,53,64,100,191) for j in (-1,0,1)]
    for c in (1,2):
        bad_slope=bad_constant=0
        for n in orders:
            t=maximum(c,n)
            # a = u^2, b = sqrt(c) u, where u^3 = sqrt(c) n.
            a,A=cube_bounds(c*n*n*scale**3)
            b,B=cube_bounds(c*c*n*scale**3)
            # Bound t strictly using a lower bound for the right side.
            require(3*t*scale < 3*(n-1)*scale -3*A + 2*b,'bound',n,c,t)
            # Use upper bounds to test stronger estimates under these scalar hypotheses only.
            bad_slope+=2*t*scale >= 2*(n-1)*scale -2*a + B
            bad_constant+=3*t*scale >= 3*(n-2)*scale -3*a + 2*B
        require(bad_slope*bad_constant>0,'sensitivity',c)
        print('PASS c =',c,len(orders),'extrema,',bad_slope,'violations at coefficient 1/2,',
              bad_constant,'with constant -2')


if __name__=='__main__':
    main()
