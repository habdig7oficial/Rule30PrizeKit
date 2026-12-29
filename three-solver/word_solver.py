#!/usr/bin/env python3
"""Is there a word that obeys the rules of a repeating center of the machine `Three` (Rule30PairEcho)?  Uses the SAT solver CaDiCaL.

  word_solver.py window V TOP LEFT RIGHT [options]   cells -LEFT..RIGHT around a black cell 0, levels V..TOP, no period used
  word_solver.py circle A N [options]                whole circle of length 2^A * N (N odd), every level from A on

Rules (S_k(t) = xor of two(t-2^i) for i<k, two(t) = c(t) and c(t+1)):
  black: c(t)=1                        ->  S_k(t) = not c(t+1)
  mono : c(t)=c(t+1)=0, S_k(t)=1       ->  S_k(t+1) xor c(t+2) = 1
A rule is used at a level only where all of its cells lie in the window.
Options: pair (cells 0 and 1 black)   wbw (extra rule by ParkerGrootenhuis: center 0,1,0 at t,t+1,t+2 -> cell 1 not black at both t and t+2)
  avoid (add the consequence that a copy of a pair falls on white)   nomono (control: without the rule of cell 1)   white (control: cell 0 not forced)
  word=110000 (control: force a repeating word)   trim (count the proof steps that are really used)   emit=FILE (write the CNF, do not solve)
  seconds=60   seed=1
A word that is found is rechecked from the definition. Solver path: environment variable CADICAL, else PATH, else the copy that comes with Lean."""
import sys,subprocess,glob,os,tempfile,time,shutil
if len(sys.argv)<4 or sys.argv[1] not in('window','circle'):sys.exit(__doc__)
mode=sys.argv[1];k0=6 if mode=='window' else 4;A=list(map(int,sys.argv[2:k0]));O=sys.argv[k0:]
val=lambda n,d:next((o.split('=',1)[1] for o in O if o.startswith(n+'=')),d)
SEC,SEED=val('seconds','60'),val('seed','1');NV=0;cl=[]
def var():
    global NV;NV+=1;return NV
if mode=='window':
    v,top,L,R=A;T=range(-L,R+1);at=lambda t:t if -L<=t<=R else None;shift=lambda i:2**i
else:
    v,N=A;P=2**v*N;d=1
    if N%2==0:sys.exit('N must be odd')
    while pow(2,d,N)!=1%N:d+=1
    top=v+2*d-1;T=range(P);at=lambda t:t%P;shift=lambda i:pow(2,i,P)     # two rounds of the delays cancel, so these are all levels
c={t:var() for t in T};C=lambda t:c.get(at(t));two={};S={}
for t in T:
    if C(t+1):x=two[t]=var();cl+=[[-x,c[t]],[-x,C(t+1)],[x,-c[t],-C(t+1)]]
for t in T:
    e=at(t-1)
    if e in two:S[1,t]=two[e]
for k in range(2,top+1):
    for t in T:
        a,b=S.get((k-1,t)),two.get(at(t-shift(k-1)))
        if a and b:x=S[k,t]=var();cl+=[[-x,a,b],[-x,-a,-b],[x,-a,b],[x,a,-b]]
for k in range(v,top+1):
    for t in T:
        s,n,m=S.get((k,t)),C(t+1),C(t+2)
        if not s or not n:continue
        cl+=[[-c[t],s,n],[-c[t],-s,-n]];u=S.get((k,at(t+1)))
        if u and m and 'nomono' not in O:cl+=[[c[t],n,-s,u,m],[c[t],n,-s,-u,-m]]
        w,m3=S.get((k,at(t+2))),C(t+3)                                  # cell 1 at a white tick is S xor the next cell
        if 'wbw' in O and w and m3:cl+=[[c[t],-n,m,s,w,-m3],[c[t],-n,m,s,-w,m3]]
if 'avoid' in O:
    for k in range(v,top):
        for t in T:
            e=at(t-shift(k))
            if e in two:cl.append([-c[t],-two[e]])
if 'white' not in O:cl.append([c[0]])
if 'pair' in O:cl.append([c[1]])
w=val('word',None)
if w:cl+=[[c[t] if w[t%len(w)]=='1' else -c[t]] for t in T]
name=f'window levels {v}..{top} cells {-A[2]}..{A[3]}' if mode=='window' else f'circle 2^{v}*{N}, levels {v}..{top}'
D=tempfile.mkdtemp();f=val('emit',D+'/f.cnf')
with open(f,'w') as h:h.write(f'p cnf {NV} {len(cl)}\n'+'\n'.join(' '.join(map(str,z))+' 0' for z in cl)+'\n')
if val('emit',None):shutil.rmtree(D);sys.exit(f'{name}: written, {NV} variables, {len(cl)} clauses')
exe=os.environ.get('CADICAL') or shutil.which('cadical') or next(iter(glob.glob(os.path.expanduser('~/.elan/toolchains/*/bin/cadical'))),None)
if not exe:sys.exit('CaDiCaL not found: set CADICAL')
t0=time.time();o=subprocess.run([exe,'-t',SEC,'--seed='+SEED]+(['--lrat','--no-binary',f,D+'/l'] if 'trim' in O else [f]),capture_output=True,text=True).stdout
r='NO WORD' if 's UNSAT' in o else 'WORD FOUND' if 's SATIS' in o else 'undecided';g=''
if r=='WORD FOUND':
    V={abs(int(z)):int(z)>0 for l in o.split('\n') if l[:1]=='v' for z in l.split()[1:]};W={t:int(V[c[t]]) for t in T}
    tw=lambda t:W[at(t)]&W[at(t+1)];bad=0;lo=T[0]
    for k in range(v,top+1):
        for t in T:
            if mode=='window' and (t-2**(k-1)<lo or t+2>T[-1]):continue
            s=lambda u:sum(tw(u-shift(i)) for i in range(k))%2
            if W[t]:bad+=s(t)==W[at(t+1)]
            elif not W[at(t+1)] and s(t) and 'nomono' not in O:bad+=(s(t+1)^W[at(t+2)])!=1
    g=f', {sum(W.values())} black of {len(W)}, broken rules {bad}: '+''.join(str(W[t]) for t in T)
elif r=='NO WORD':
    g=', conflicts '+next(l.split()[2] for l in o.split('\n') if l.startswith('c conflicts:'))
    if 'trim' in O:
        H={};M=len(cl)
        for l in open(D+'/l'):
            z=l.split()
            if z[1]=='d':continue
            i=z.index('0');last=int(z[0]);H[last]=[int(q) for q in z[i+1:-1]]
            if i==1:break
        need={last}
        for i in sorted(H,reverse=True):
            if i in need:need.update(H[i])
        st=[i for i in need if i in H];g+=f', proof steps {len(H)}, used {len(st)}, look-ups {sum(len(H[i]) for i in st)}'
shutil.rmtree(D);print(f'{name} {" ".join(O)}: {r}{g} ({time.time()-t0:.0f}s)',flush=True)
