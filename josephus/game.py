# Two-direction Josephus game (Matsui et al., RIMS Kokyuroku 1652, Example 2 program), with explicit state.
# State: alive persons in clockwise order; s1 = person process 1 will skip next; s2 = person process 2 will skip next.
def run(n, stop=None):
    """returns (elimination log [(who, person)], final state (alive list, s1, s2)) after n-stop eliminations (stop = number left)"""
    p=list(range(1,n+1)); q=list(p); log=[]
    stop = 1 if stop is None else stop
    while len(p)>stop:
        p=p[1:]+p[:1]; u=p[0]; p=p[1:]; q.remove(u); log.append((1,u))
        if len(p)==stop: break
        q=q[-1:]+q[:-1]; v=q[-1]; q=q[:-1]; p.remove(v); log.append((2,v))
    # p front = next skip of process 1 (p is alive in clockwise order from there); q last = next skip of process 2
    return log, (p, p[0], q[-1])
def JI(n): return run(n)[1][0][0]
if __name__=="__main__":
    import sys
    Q=int(sys.argv[1]) if len(sys.argv)>1 else 3
    for r in range(8):
        n=8*Q+r; m=2*Q+(r>=4)
        log,(p,s1,s2)=run(n,m)
        print("n=8q+%d=%d left %d"%(r,n,m)); print("  P1:",[x for w,x in log if w==1]); print("  P2:",[x for w,x in log if w==2]); print("  alive cw from s1:",p,"s1",s1,"s2",s2)
