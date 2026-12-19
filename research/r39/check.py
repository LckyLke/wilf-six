"""Independent exact verification. Only Python's standard library is needed."""
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
import sys

U = 1_000_000
D = 2*U*U


def need(p, *args):
    if not p:
        raise ArithmeticError(args)


def check(n, K, J, X, weights):
    need(type(n) is int and type(K) is int and type(J) is int)
    need(n >= 2 and K > n and J >= 2)
    need(all(type(v) is int and v >= 0 for v in X))
    w = Counter(weights)
    eq = {"mass", "one", "axes"}
    ge = {"shift", "step", "hall"}
    ge.update(f"order{a}" for a in range(2, n))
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

    checked = tails = 0
    least = None
    for s in range(1,n+1):
        for l in range(s,K+1):
            for h in range(J+1):
                for t in range(s+1):
                    for r in range(n-s+1):
                        if (t+r==n) != (h==0):
                            continue
                        for d in range(l if t==s else t,(l-s+t if t else 0)+1):
                            b = d+t+r
                            p = price(s,l,h,t,r,d)
                            gap = D*h*b + 2*U*sum(X[:b])-p
                            need(gap>=0, 'local', n,s,l,h,t,r,d, gap)
                            least = gap if least is None else min(least,gap)
                            checked += 1
                            if l == K:
                                for delta in range(int(t==s),int(t>0)+1):
                                    v=price(s,K+1,h,t,r,d+delta)
                                    need(v-p <= D*h*delta, 'tail',n,s,h,t,r,d,delta,v-p-D*h*delta)
                                    tails += 1
    R = n*(w['one']+w['axes']+w['shift']+sum(w[f"order{a}"] for a in range(2,n)))
    R -= 2*n*(n-1)*w['hall']
    G = w['mass'] - (n-1)*U*U - sum(x*x for x in X)
    B = w['mass'] - U*U - R
    need(G>0 and checked>0 and tails>0)
    return checked, tails, least, G, B, B//G+1, (B+D)//G+1


if __name__ == "__main__":
    print("e K J P profiles tails min_gap G B Wilf strict")
    for n in map(int,sys.argv[1:] or [4,5,6,7]):
        data = json.loads(Path(__file__).with_name(f"n{n}.json").read_text())
        need(data['n']==n)
        print(n+1, data["K"],data["J"],len(data["X"]),*check(**data), flush=True)
