"""Exact first-return indices from the 40 PIGAME fractions (OEIS A395539)."""
from pathlib import Path
import sys

def setup(k):
    # Registers a,b,c,d,e are the valuations at 2,3,5,7,11.
    a,b,c,d,e=k,0,0,0,0
    s=1                    # the starting power of two has moved to control 89
    while True:
        s+=2*c+3
        e+=c+1
        c=2
        d+=2               # now at 19
        while True:
            s+=2*e
            c+=2*e
            e=0
            if b:
                b-=1
                s+=1        # back to 89
                break
            if a:
                a-=1
                s+=3+2*d
                b+=5*d
                d=0         # back to 19
            else:
                return s+3,b+1,c,d # 19 -> 83 -> 37 -> 23

def first_index(k):
    steps,b,n,d=setup(k)
    for c in range(n,1,-1):
        steps+=d*(4+6*c)+b*(4*c-1)+4
        b,d=c*d,(c-1)*b
    steps+=8*d+1
    q=b//d
    return steps+2*b+q*(3+2*d)+d+2+q//10,q%10

if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    assert setup(0)==(9,1,4,2) and first_index(0)==(776,3)
    assert setup(1)==(32652,1,8188,20)
    assert setup(2)==(41538374868278621028243970633759695,1,10384593717069655257060992658440188,200)
    index,digit=first_index(1)
    assert digit==1
    path=Path(__file__).with_name("A399512-index.txt")
    if path.exists():
        assert path.read_text().strip()==str(index)
    else:
        path.write_text(str(index)+"\n")
    print("A399512 first return",len(str(index)),"digits",str(index)[:25],str(index)[-25:])
    print("A399514 initial constants",setup(2))
