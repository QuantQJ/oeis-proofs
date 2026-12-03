# Checks every statement used in PROOF.md against the game program, for q = 1..QMAX.
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from game import run, JI
QMAX=int(sys.argv[1]) if len(sys.argv)>1 else 150

# (0) state-based definition (Section 1 of PROOF.md) == list program of the paper
def run_state(n, stop=1):
    alive=list(range(1,n+1)); s1=1; s2=n; log=[]
    succ=lambda x: alive[(alive.index(x)+1)%len(alive)]
    pred=lambda x: alive[(alive.index(x)-1)%len(alive)]
    turn=1
    while len(alive)>stop:
        if turn==1:
            e=succ(s1); ns1=succ(e)
            if s2==e: s2=pred(e)
            alive.remove(e); s1=ns1; log.append((1,e))
        else:
            e=pred(s2); ns2=pred(e)
            if s1==e: s1=succ(e)
            alive.remove(e); s2=ns2; log.append((2,e))
        turn=3-turn
    return log,(alive,s1,s2)
ok=True
for n in range(1,400):
    for stop in (1,max(1,n//4)):
        l1,(p,a1,a2)=run(n,stop); l2,(al,b1,b2)=run_state(n,stop)
        if l1!=l2 or sorted(p)!=al or (len(al)>1 and (a1,a2)!=(b1,b2)): ok=False; print("state def mismatch",n)
print("state-based definition == paper's list program, n<400:", ok)

# (1) claimed elimination orders and final states, per residue r
def claim(q,r):
    n=8*q+r
    P1=[];P2=[]
    if r==0:
        P1=[2*j for j in range(1,2*q+1)]+[4*q+4+4*j for j in range(q)]
        P2=[8*q+1-2*j for j in range(1,2*q+1)]+[4*q-3-4*j for j in range(q)]
        lab=lambda i: 4*i-1 if i<=q else 4*i-2
    if r==1:
        P1=[2*j for j in range(1,2*q+1)]+[4*q+3+4*j for j in range(q)]+[1]
        P2=[8*q+2-2*j for j in range(1,2*q+1)]+[4*q-1-4*j for j in range(q)]
        lab=lambda i: 8*q+5-4*i
    if r==2:
        P1=[2*j for j in range(1,2*q+2)]+[4*q+6+4*j for j in range(q)]
        P2=[8*q+3-2*j for j in range(1,2*q+1)]+[4*q-1-4*j for j in range(q)]+[8*q]
        lab=lambda i: 4*i-3 if i<=q+1 else 4*i-4
    if r==3:
        P1=[2*j for j in range(1,2*q+2)]+[4*q+5+4*j for j in range(q)]+[3]
        P2=[8*q+4-2*j for j in range(1,2*q+1)]+[4*q+1-4*j for j in range(q+1)]
        lab=lambda i: 8*q+7-4*i
    if r==4:
        P1=[2*j for j in range(1,2*q+2)]+[4*q+6+4*j for j in range(q)]+[1]
        P2=[8*q+5-2*j for j in range(1,2*q+2)]+[4*q-1-4*j for j in range(q)]
        lab=lambda i: 8*q+8-4*i if i<=q+1 else 8*q+9-4*i
    if r==5:
        P1=[2*j for j in range(1,2*q+2)]+[4*q+5+4*j for j in range(q+1)]
        P2=[8*q+6-2*j for j in range(1,2*q+2)]+[4*q+1-4*j for j in range(q+1)]
        lab=lambda i: 4*i-1
    if r==6:
        P1=[2*j for j in range(1,2*q+3)]+[4*q+8+4*j for j in range(q)]+[3]
        P2=[8*q+7-2*j for j in range(1,2*q+2)]+[4*q+1-4*j for j in range(q+1)]
        lab=lambda i: 8*q+10-4*i if i<=q+1 else 8*q+11-4*i
    if r==7:
        P1=[2*j for j in range(1,2*q+3)]+[4*q+7+4*j for j in range(q+1)]
        P2=[8*q+8-2*j for j in range(1,2*q+2)]+[4*q+3-4*j for j in range(q+1)]+[8*q+5]
        lab=lambda i: 4*i-3
    return P1,P2,lab
ok=True
for q in range(1,QMAX+1):
    for r in range(8):
        n=8*q+r; m=2*q+(r>=4)
        log,(p,s1,s2)=run(n,m)
        P1,P2,lab=claim(q,r)
        if [x for w,x in log if w==1]!=P1 or [x for w,x in log if w==2]!=P2: ok=False; print("order mismatch",q,r)
        L=[lab(i) for i in range(1,m+1)]
        mirrored = (n-m)%2==1
        if mirrored != (r in (1,3,4,6)): ok=False
        if not mirrored:   # process 1 to move: alive clockwise from s1 is lab(1..m), s2 = lab(m)
            if p!=L or s1!=L[0] or s2!=L[-1]: ok=False; print("state mismatch",q,r)
        else:              # process 2 to move: alive counterclockwise from s2 is lab(1..m), s1 = lab(m)
            cc=[p[0]]+p[1:][::-1]   # counterclockwise from s1
            k=cc.index(s2); cc=cc[k:]+cc[:k]
            if cc!=L or s2!=L[0] or s1!=L[-1]: ok=False; print("state mismatch",q,r)
        if q<=40 and JI(n)!=lab(JI(m)): ok=False; print("JI mismatch",q,r)
print("elimination orders, final states and labellings as claimed, q=1..%d, all r:"%QMAX, ok)
# (2) Theorem 2 as printed
ok=True; J={n:JI(n) for n in range(1,1300)}
for n in range(8,1300):
    q,r=divmod(n,8); a=J[2*q]; b=J[2*q+1]
    v=[4*a-1-a//(q+1), 8*q+5-4*a, 4*a-3-a//(q+2), 8*q+7-4*a, 8*q+8-4*b+b//(q+2), 4*b-1, 8*q+10-4*b+b//(q+2), 4*b-3][r]
    if v!=J[n]: ok=False
print("Theorem 2 formulas == game, n=8..1299:", ok, " JI(1..7) =", [J[n] for n in range(1,8)])
