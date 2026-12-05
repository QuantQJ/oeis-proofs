"""Independent fixed-valuation native replay. The GP proof covers smaller valuations."""
import os,sys,subprocess,json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
lower,upper=map(int,sys.argv[1:])
exe=os.environ.get('CENSUS_BIN',str(root/'census'))
last=((575651577856>>lower)-1)|1
def check(l):
    r=min(last,l+199998)
    output=subprocess.check_output([exe,str(l),str(r),str(lower),str(upper)],text=True)
    rows=output.splitlines()
    n=list(map(int,rows[-1].split()[1:]))
    if len(n)!=8 or n[1]!=sum(n[2:6]) or n[0]!=(r-l)//2+1:raise ArithmeticError((l,n))
    return l,r,n,rows[:-1]
totals=[0]*8;hits=[];chain='0'*64
for i,(l,r,t,notes) in enumerate(ThreadPoolExecutor(max_workers=2).map(check,range(1,last+1,200000))):
    totals=[x+y for x,y in zip(totals,t)];hits+=notes
    chain=sha256((chain+json.dumps([l,r,t,notes])).encode()).hexdigest()
    if i%20==0:print('odd part through',r,flush=True)
print(json.dumps(dict(first_exp=lower,last_exp=upper,odd_part_to=last,totals=totals,hits=hits,digest=chain)),flush=True)
