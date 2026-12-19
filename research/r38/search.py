from collections import Counter, defaultdict
from functools import lru_cache
import sys
import itertools as it
import numpy as np
from scipy.optimize import linprog
import scipy.sparse as sp

def bits(x):
    while x:
        yield x & -x
        x -= x & -x

def masks(n):
    return sorted(range(1,1<<n), key=lambda a: (a.bit_count(),a))

@lru_cache(None)
def complexes(n):
    perms=list(it.permutations(range(n)))
    maps=[[sum((a>>j&1)<<i for i,j in enumerate(p)) for a in range(1<<n)] for p in perms]
    S=masks(n)
    out={}
    def rec(i,T):
        if i==len(S):
            key=tuple(sorted(T))
            if key not in out:
                for p in maps: out[tuple(sorted(p[a] for a in T))]=key
            return
        a=S[i]
        rec(i+1,T)
        if all(a-b in T for b in bits(a)):
            rec(i+1,T | {a})
    rec(n,set(S[:n]))
    return list(dict.fromkeys(out.values()))

def face_count(n,T):
    return Counter((a.bit_count(), n-a.bit_count()-sum(a|i in T for i in bits(((1<<n)-1)^a)),
                   max((b^a).bit_count() for b in T if b&a==a)) for a in T)

def columns(n,K,J):
    for s in range(1,n+1):
        for l in range(s,K+2):
            for t in range(s+1):
                for r in range(n-s+1):
                    for d in sorted({l if t==s else t,l-s+t if t else 0}):
                        for h in range(J+1):
                            if (h==0)==(t+r==n):
                                yield s,l,t,r,d,h

@lru_cache(None)
def model(n,K,J,P):
    vals=np.array(list(columns(n,K,J))).T
    s,l,t,r,d,h=vals
    k=t+r; b=k+d
    A, B, names = [], [], []
    def row(name, values, rhs=0):
        names.append(name)
        A.append(values)
        B.append(rhs)
    def edges(i, j=0):
        for q in range(max(1, i-1), K-1):
            f = (s == i)*(s-t) + (s == i-1)*(n-s-r)
            for tag, g, x in (("E", f, i), ("U", f+(s == i)*(l-d), q+1)):
                src, dst = l == q, (l == q+1) & (s == i)
                key = f"{tag}{i}.{q}"
                if j:
                    src &= h <= j
                    dst &= h < j
                    key += f".{j}"
                row(key, x*dst-g*src)
    row("mass", 0*s+1,-1)
    row("one", 1*(l == 1), n)
    row("axes", (s == 1)*t, n)
    for i in range(1, n+1):
        row(f"L{i}", (n-i-r)*(s == i)-t*(s == i+1))
        row(f"P{i}", (i-d)*(s == i))
        edges(i)
    neq = len(A)
    row("shift", 1-(n+1-s)*(k == 0)-1*((k == 1) & (t == 0)), n)
    for a in range(2,n):
        row(f"order{a}",np.minimum(k,a)-(n-s)*(k<a)-r*(k==a),n)
    row("step", d*((s >= n-1) & (h > 0))-(n-1)*(s == n))
    row("hall", 2*(n-s)*(n-s-1)-k*(k-1), -2*n*(n-1))
    for i in range(1, n+1):
        for j in range(1, J):
            row(f"Z{i}.{j}", (s == i)*(i*(h >= j)-l*(h == j)))
            edges(i, j)
    for q in range(1,K-1):
        for j in range(2,J+1):
            row(f"rise{q}.{j}",s*(l==q+1)*(h>=j-1)-1*((l==q)&(h>=j)))
        for j in range(2,min(n,4)+1):
            row(f"ord{q}.{j}",(n-k)*(l==q)*(k<j)-s*(l==q+1)*(k<j))
    for i in range(1,n+1):
        for q in range(max(1,i-1),K-1):
            dest=(l==q+1)&(s==i)
            src=(l==q)&(s==i)
            pre=(l==q)&(s==i-1)
            for a,j in [(0,0),(1,0),(2,0),(n,1),(n,2),(n,3),(0,1),(1,1)]:
                if j>=J or a<n-i and False:continue
                N=dest&(k<=a)&(h>=j)
                F=(k<=a)&(h>=min(j+1,J))
                f=f"{i}.{q}.{a}.{j}"
                if q>=i:row('D'+f,src*F*(l-d)-(q+1-i)*N)
                if 2*i>q+1 and i>1: row('Eo'+f,pre*F*(n-s-r)-(2*i-q-1)*N)
                if a<n:row('Do'+f,F*(src*(s-t)+pre*(n-s-r))-i*N)
    matrix = np.array(A)
    matrix[:, l == K+1] -= matrix[:, l == K]
    A=sp.csc_matrix(np.c_[matrix,-np.array(B)])
    rhs=np.zeros(A.shape[0]); rhs[0]=1
    Q=h*b
    Q[l==K+1] -= Q[l==K]
    levels=(b>=np.arange(1,P+1)[:,None])*(l<=K)
    return vals,names,neq,A,rhs,Q,levels

def run(n,T,K=11,J=4,P=16,m0=None,m1=None,iters=4, pr=False, cap=None,raw=False,ng=0, depth=None, cutoff=None, skip=False):
    if m0 is None: m0=3*(n+1)+1
    v,names,neq,F,c,Q,levels=model(n,K,J,P)
    s,l,t,r,d,h=v
    extra=[]; ge=[]; keep=s>0
    if isinstance(T,int):
        keep &= s<=T
        keep &= (s<T)|(r==n-s)
        T=None
    if isinstance(T,dict):
        from coarse import spec
        minr,minh,rows=spec(n,T['group'])
        keep &= (r>=np.array([minr[i] for i in s]))
        sqfree=s<0
        for (i,z),vmin in minh.items():
            sqfree |= (s==i)&(r==z)&(h>=min(vmin,J))
        keep &= (l>s)|sqfree
        for i,lo,hi,mn,mx in rows:
            a=(s==i)&(s==l)&(r>=lo)&(r<=hi)
            name=f"F{i}.{lo}.{hi}"
            if mn==mx:extra.append((name,a,mn))
            else:
                if mn:ge.append((name+'l',a,mn))
                ge.append((name+'u',-1*a,-mx))
    elif T is not None:
        count=face_count(n,T)
        minr={i:min((z for a,z,b in count if a==i),default=n) for i in range(1,n+1)}
        keep &= (r>=np.array([minr[i] for i in s]))
        sqfree=s<0
        for i,z in sorted(set((i,z) for i,z,b in count)):
            a=(s==i)&(l==i)&(r==z)
            j=min(min(J,b) for u,y,b in count if (u,y)==(i,z))
            sqfree |= a & (h>=j)
            extra.append((f"F{i}.{z}",a, sum(cnt for (u,y,b),cnt in count.items() if (u,y)==(i,z))))
        keep &= (l>s)|sqfree
    if cap is not None: keep &= l+h<=cap
    if depth is not None: keep &= l+h<=depth
    sel=np.r_[keep,True]
    F=F[:,sel]
    A=F[:neq]; b=c[:neq]
    eqnames=names[:neq];genames=names[neq:]
    if extra:
        A=sp.vstack([A,sp.csr_matrix([np.r_[a[keep],-targ] for name,a,targ in extra])])
        b=np.r_[b,np.zeros(len(extra))]
        eqnames=eqnames+[name for name,a,targ in extra]
    G=-F[neq:]; g=-c[neq:]
    if ge:
        G=sp.vstack((G,-sp.csr_matrix([np.r_[a[keep],-targ] for name,a,targ in ge])))
        g=np.r_[g,np.zeros(len(ge))]
        genames=genames+[e[0] for e in ge]
    if raw: return v[:,keep],eqnames,genames,A,b,G,g
    low=np.maximum(h,2*(t+r<ng))
    if depth is not None and ng==0: low=np.maximum(low,depth-2*l)
    if cutoff is not None: low=np.maximum(low,cutoff-2*l)
    if depth is not None:
        G=sp.vstack((G,sp.csr_matrix((n+1)*np.r_[low[keep],depth])))
        g=np.r_[g,depth]
        genames=genames+['direct']
    delta=(low-h)*(l<=K)*(t+r+d)
    w=np.r_[(Q+delta)[keep],0.5]
    R=sp.csr_matrix(np.c_[levels[:,keep],np.zeros(P)])
    A=sp.block_diag((A,sp.csr_matrix((0,2*P))),format='csr')
    A=sp.vstack((A,sp.hstack((R,-sp.eye(P),sp.csr_matrix((P,P))))))
    b=np.r_[b,np.zeros(P)]
    G=sp.hstack((G,sp.csr_matrix((len(g),2*P))),format='csr')
    tangent=np.tile(np.arange(1,9)[:,None]*0.125,(1,P))
    bounds=[(0,None)]*(len(w)-1)+[(0 if m1 is None else 1/m1,1/m0)]+[(0,None)]*(2*P)
    for j in range(iters):
        a=sp.vstack([sp.hstack((sp.diags(row),-sp.eye(P))) for row in tangent])
        A_ub=sp.vstack((G,sp.hstack((sp.csr_matrix((a.shape[0],len(w))),a))))
        sol=linprog(np.r_[w,np.zeros(P),np.ones(P)], A_ub=A_ub, b_ub=np.r_[g,tangent.ravel()**2/2],A_eq=A,b_eq=b,bounds=bounds,method='highs-ds')
        if skip and sol.status==2: return (1e3,1e3,0)
        if not sol.success: raise ValueError(T,sol.message)
        u=sol.x[len(w)-1]; m=1/u if u>1e-10 else 1e15
        y=sol.x[-2*P:-P]
        lo=sol.fun-(n-1)/2
        hi=w@sol.x[:len(w)]+y@y/2-(n-1)/2
        if pr: print(j,round(lo,6),round(hi,6),round(m,2),np.round(y,3),flush=True)
        if hi< -1e-7 or lo>1e-5 or hi-lo<1e-8: break
        tangent=np.vstack((tangent,y))
    if pr:
        for i,val in zip(v[:,keep].T,sol.x):
            if val>1e-7: print(' '.join(map(str,i)), round(val*m,4))
    return lo,hi,m,sol,eqnames,genames

if __name__=="__main__":
    n=int(sys.argv[1]); C=complexes(n)
    if len(sys.argv)>2:
        i=int(sys.argv[2])
        T=None if i<0 else C[i]
        print(T)
        run(n,T,pr=True,**dict(zip(('K','J','P','m0','m1'),map(int,sys.argv[3:]))))
    else:
        print(len(C),flush=True)
        for i,T in enumerate(C):
            a,b,m,*_=run(n,T,ng=3)
            print(i,round(a,7),round(b,7),round(m,1),len(T),max(x.bit_count() for x in T),flush=True)
