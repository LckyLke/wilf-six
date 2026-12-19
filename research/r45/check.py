"""Independent exact verification. Only Python's standard library is needed."""
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
from math import comb

U = 1_000_000
D = 2*U*U


def need(p, *args):
    if not p:
        raise ArithmeticError(args)


def check(n, K, J, X, weights, p, m0, m1, case=None):
    need(n==5 and p in range(1,6) and 19 <= m0 <= m1 == 298)
    need((case in (1,2,3) and p==2) or (case is None and p!=2))
    need(type(n) is int and type(K) is int and type(J) is int)
    need(n >= 2 and K > n and J >= 2)
    need(all(type(v) is int and v >= 0 for v in X))
    w = Counter(weights)
    eq = {"mass", "one", "axes"}
    ge = {"shift", "step", "hall"}
    ge.update(f"order{a}" for a in range(2, n))
    ge.update(f"cube{i}" for i in range(1,p+1))
    rhs={None:{},1:{"umax":-1,"pmax":-8},
         2:{"umin":2,"umax":-2,"pmin":7,"pmax":-8,"deg":0},
         3:{"umin":3,"pmin":9,"deg":0}}[case]
    ge.update(rhs)
    cuts = defaultdict(list)
    for q in range(1, K-1):
        ge.update(f"rise{q}.{j}" for j in range(2, J+1))
        ge.update(f"ord{q}.{a}" for a in range(2, n+1))
    for i in range(1, n+1):
        eq.update((f"L{i}", f"P{i}"))
        ge.update(f"Z{i}.{j}" for j in range(1, J))
        for q in range(max(1, i-1), K-1):
            for tag in ('E', 'U'):
                eq.add(f"{tag}{i}.{q}")
                ge.update(f"{tag}{i}.{q}.{j}" for j in range(1, J))
            for a in range(n+1):
                for j in range(J):
                    for tag in ('D','Eo','Do'):
                        if tag == 'Eo' and i == 1:
                            continue
                        k = f"{tag}{i}.{q}.{a}.{j}"
                        ge.add(k)
                        if w[k]:
                            cuts[i,q].append((tag, a, j, w[k]))
    for key, v in w.items():
        need(type(v) is int and (key in eq or key in ge and v >= 0), key, v)

    @lru_cache(None)
    def edge(i, q, h, k, incoming):
        """Return prices per edge, per exponent and per vertex.
        Source: exponent before adding a letter. Target: vertex price only."""
        if not (1 <= i <= n and max(1,i-1) <= q <= K-2):
            return 0,0,0,0
        start = h+1 if incoming else max(1,h)
        E, F = (w[f"{tag}{i}.{q}"] + sum(w[f"{tag}{i}.{q}.{j}"]
                for j in range(start,J)) for tag in ('E','U'))
        # old = outgoing on support, new = outgoing outside support
        old = new = -E-F
        exponent = -F
        vertex = i*E+(q+1)*F
        for tag,a,j,z in cuts[i,q]:
            if k > a or h < (j if incoming else j+1):
                continue
            if tag == 'D':
                exponent += z
                vertex -= (q+1-i)*z
            if tag == 'Do':
                old += z
                new += z
                vertex -= i*z
            if tag == 'Eo':
                new += z
                vertex -= (2*i-q-1)*z
        return old, new, exponent, vertex

    def price(s,l,h,t,r,d):
        k = t+r
        y = w['mass'] + (l==1)*w['one'] + (s==1)*t*w['axes']
        if s==l and r<=n-p and h>=min(J,p-s):
            y += w[f'cube{s}']
        if case is not None:
            y += (l==1 and r==0)*(w['umin']-w['umax'])
            y += (l==s==2)*(w['pmin']-w['pmax'])
            y -= (l==1 and r>4-case)*w['deg']
        y += (n-s-r)*w[f"L{s}"] - t*w[f"L{s-1}"] + (s-d)*w[f"P{s}"]
        y += w['hall']*(2*(n-s)*(n-s-1)-k*(k-1))
        y += w['step']*((s>=n-1 and h>0)*d - (n-1)*(s==n))
        for a in range(1,n):
            y += w['shift' if a==1 else f"order{a}"]*(min(a,k)-(n-s)*(k<a)-r*(k==a))
        for j in range(1,J):
            y += w[f"Z{s}.{j}"]*(s*(h>=j)-l*(h==j))
        for j in range(2,J+1):
            y += s*(h>=j-1)*w[f"rise{l-1}.{j}"] - (h>=j)*w[f"rise{l}.{j}"]
        for a in range(k+1,n+1):
            y += (n-k)*w[f"ord{l}.{a}"]-s*w[f"ord{l-1}.{a}"]
        old,_,exponent,_ = edge(s,l,h,k,False)
        new = edge(s+1,l,h,k,False)[1]
        y += old*(s-t) + new*(n-s-r) + exponent*(l-d)
        y += edge(s,l-1,h,k,True)[3]
        return y

    # Compute the largest possible length for every support.
    # No truncation or assumption on slopes is required.
    least = None
    checked = 0
    limits = []
    for s in range(1,p+1):
        limit=s-1
        for z in range(s,m1):
            box=2**(s-1)*(z-s+2)
            q=max(1,z-1)
            if (n+1)*box*(q-1) < 2*m1*q:
                limit=z
        limits.append(limit)
        for l in range(s,limit+1):
            for h in range(min(J,limit-l)+1):
                for t in range(s+1):
                    for r in range(n-s+1):
                        if (t+r==n) != (h==0) or (s==p and r!=n-s):
                            continue
                        for d in range(l if t==s else t,(l-s+t if t else 0)+1):
                            b=d+t+r
                            gap=D*h*b+2*U*sum(X[:b])-price(s,l,h,t,r,d)
                            need(gap>=0, 'local',n,s,l,h,t,r,d,gap)
                            least=gap if least is None else min(least,gap)
                            checked+=1
    R=n*(w['one']+w['axes']+w['shift']+sum(w[f"order{a}"] for a in range(2,n)))
    R-=2*n*(n-1)*w['hall']
    R+=sum(comb(p,i)*w[f'cube{i}'] for i in range(1,p+1))
    R+=sum(w[key]*v for key,v in rhs.items())
    G=w['mass']-(n-1)*U*U-sum(x*x for x in X)
    B=w['mass']-U*U-R
    need(checked>0 and G*m0>B and G*m1>B)
    return checked,least,G,B,limits


if __name__=="__main__":
    print('case m0 m1 profiles min_gap G B length_caps')
    for p,minimum in enumerate((19,19,161,267,19),1):
        for case in ([1,2,3] if p==2 else [None]):
            name=f"s{p}" if case is None else f"s{p}-{case}"
            data=json.loads(Path(__file__).with_name(name+".json").read_text())
            need(data['p']==p and data['m0']==minimum and data['m1']==298 and data.get('case')==case)
            print(name,minimum,298,*check(**data),flush=True)
