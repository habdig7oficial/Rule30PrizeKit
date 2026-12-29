#!/usr/bin/env python3
"""Splits "no black cell is possible" into a chain of small facts.  Same rules as word_solver.py, levels V..TOP, no period used.

  small_facts.py V TOP LEFT RIGHT MAXLEN CONFLICTS SECONDS [wbw]        example: small_facts.py 5 8 300 300 7 8000 52

Each fact says: this short pattern of the center is impossible, given the facts found in earlier rounds. CONFLICTS limits the size of one fact.
The chain is complete when the pattern "1" is impossible."""
import sys,subprocess,glob,os,tempfile,time,itertools,shutil
from concurrent.futures import ThreadPoolExecutor
if len(sys.argv)<8:sys.exit(__doc__)
v,top,L,R,ML,CF,SEC=map(int,sys.argv[1:8]);WBW='wbw' in sys.argv[8:];NV=0;cl=[];T0=time.time()
exe=os.environ.get('CADICAL') or shutil.which('cadical') or next(iter(glob.glob(os.path.expanduser('~/.elan/toolchains/*/bin/cadical'))),None)
if not exe:sys.exit('CaDiCaL not found: set CADICAL')
def var():
    global NV;NV+=1;return NV
T=range(-L,R+1);c={t:var() for t in T};two={};S={}
for t in T[:-1]:x=two[t]=var();cl+=[[-x,c[t]],[-x,c[t+1]],[x,-c[t],-c[t+1]]]
for t in T[1:]:S[1,t]=two[t-1]
for k in range(2,top+1):
    for t in T:
        a,b=S.get((k-1,t)),two.get(t-2**(k-1))
        if a and b:x=S[k,t]=var();cl+=[[-x,a,b],[-x,-a,-b],[x,-a,b],[x,a,-b]]
for k in range(v,top+1):
    for t in T[:-1]:
        s,n,m=S.get((k,t)),c[t+1],c.get(t+2)
        if not s:continue
        cl+=[[-c[t],s,n],[-c[t],-s,-n]];u=S.get((k,t+1))                 # black
        if u and m:cl+=[[c[t],n,-s,u,m],[c[t],n,-s,-u,-m]]               # mono
        w,m3=S.get((k,t+2)),c.get(t+3)
        if WBW and w and m3:cl+=[[c[t],-n,m,s,w,-m3],[c[t],-n,m,s,-w,m3]]
for k in range(v,top):                                                   # a copy of a pair falls on white (follows from `black`)
    for t in T:
        if t-2**k in two:cl.append([-c[t],-two[t-2**k]])
bad=[];lines=[' '.join(map(str,z))+' 0' for z in cl]
everywhere=lambda p:[' '.join(str(-c[t+i] if ch=='1' else c[t+i]) for i,ch in enumerate(p))+' 0' for t in range(-L,R-len(p)+2)]
def test(p):
    if time.time()-T0>SEC:return p,None,0
    A=lines+[f"{c[i-len(p)//2] if ch=='1' else -c[i-len(p)//2]} 0" for i,ch in enumerate(p)]
    f=tempfile.NamedTemporaryFile('w',suffix='.cnf',delete=False);f.write(f'p cnf {NV} {len(A)}\n'+'\n'.join(A)+'\n');f.close()
    o=subprocess.run([exe,'-c',str(CF),'-t','20',f.name],capture_output=True,text=True).stdout;os.unlink(f.name)
    n=[l.split()[2] for l in o.split('\n') if l.startswith('c conflicts:')]
    return p,'s UNSAT' in o,int(n[0]) if n else 0
P=[''.join(x) for n in range(1,ML+1) for x in itertools.product('01',repeat=n) if '1' in x];tot=big=0
with ThreadPoolExecutor(os.cpu_count()) as E:
    for r in range(1,100):
        Q=[p for p in P if not any(b in p for b in bad)]
        if not Q or time.time()-T0>SEC:break
        add=[]
        for p,yes,n in sorted(E.map(test,Q),key=lambda z:len(z[0])):
            if yes and not any(a in p for a,_ in add):add.append((p,n))
        if not add:break
        for p,n in add:bad.append(p);lines+=everywhere(p);tot+=n;big=max(big,n)
        print(f'round {r}, {time.time()-T0:.0f}s, {len(Q)} tried, impossible (conflicts):',' '.join(f'{p}({n})' for p,n in add),flush=True)
        if '1' in bad:break
print('COMPLETE: no black cell' if '1' in bad else 'INCOMPLETE',f'levels {v}..{top}, cells {-L}..{R}{" wbw" if WBW else ""}: {len(bad)} facts, {tot} conflicts in all, largest {big}, {time.time()-T0:.0f}s')
