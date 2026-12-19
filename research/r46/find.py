"""Optional candidate search. No floating point results are used by verify.py."""

from pathlib import Path
import numpy as np
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "r38"))
from search import model, complexes, bits
from scipy import sparse as sp
from scipy.optimize import linprog
from itertools import permutations
from basic import need
from check import test, PERM
import json

bc = np.array([i.bit_count() for i in range(32)])


def sub(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def run(
    i,
    K=10,
    J=5,
    m0=19,
    m1=None,
    limit=7,
    bonus=0,
    sm=None,
    jump=None,
    directional=True,
    use_short=False,
):
    T = complexes(5)[i]
    p = max(x.bit_count() for x in T)
    if not m1:
        m1 = 160 if p == 3 else 266
    if jump is None:
        jump = p
    perms = [
        [sum(1 << j for k, j in enumerate(P) if x >> k & 1) for x in range(32)]
        for P in permutations(range(5))
    ]
    auto = [
        a for a in perms if (sm is None or a[sm] == sm) and all(a[x] in T for x in T)
    ]
    reps = [x for x in T if min(a[x] for a in auto) == x]
    face = {x: sum(j for j in bits(31 - x) if x + j in T) for x in T}
    mind = {x: max((y - x).bit_count() for y in T if x & y == x) for x in T}
    n = 5
    P = K + n
    cols, names, neq, F, c, Q, levels = model(n, K, J, P)
    idx = {tuple(col): j for j, col in enumerate(cols.T)}

    def generate():
        for x in reps:
            s = x.bit_count()
            u = face[x]
            for a in sub(u):
                if min(b[a] for b in auto if b[x] == x) < a:
                    continue
                for m in sub(x):
                    if min(b[m] for b in auto if b[x] == x and b[a] == a) < m:
                        continue
                    r = 5 - s - a.bit_count()
                    t = m.bit_count()
                    for l in range(s, K + 2):
                        if l == s and a != u:
                            continue
                        for h in range(J + 1):
                            if (t + r == 5) != (h == 0):
                                continue
                            if l == s and h < min(mind[x], J):
                                continue
                            z = l + h
                            if sm is not None:
                                big = 31 - sm
                                if x & big == x and (l > jump or l == jump and h > 0):
                                    continue
                                if (x & big).bit_count() >= jump and z > jump:
                                    continue
                                if (
                                    (x & big).bit_count() >= jump - 1
                                    and l >= jump
                                    and (a | (x ^ m)) & big
                                ):
                                    continue
                            q = max(1, z - 1)
                            if l == K + 1:
                                z -= 1
                                q = max(1, z - 1)
                            if 6 * (1 << (s - 1)) * (z - s + 2) * (q - 1) >= 2 * m1 * q:
                                continue
                            for d in sorted(
                                {l if t == s else t, l - s + t if t else 0}
                            ):
                                yield x, a, m, idx[(s, l, t, r, d, h)]

    X, A, M, ix = np.array(list(generate())).T
    s, l, t, r, d, h = cols[:, ix]
    k = t + r
    ex = []
    ge = []
    exnames = []
    genames = []

    def add(target, key, x, bound=0):
        a = x * 1
        if not a.any() and bound == 0:
            return
        a[l == K + 1] -= a[l == K]
        target.append(sp.csr_matrix(np.r_[a, bound]))
        (exnames if target is ex else genames).append(key)

    def orbit(x):
        return sorted({b[x] for b in auto})

    def isin(y, V):
        return np.isin(y, V)

    for x in reps:
        U = orbit(x)
        j = x.bit_count()
        B = isin(X, U)
        add(ex, f"face:{x}", (l == s) & B, -len(U))
        inc = np.zeros(len(X), int)
        for bi in bits(31):
            inc += ((A & bi) > 0) * isin(X | bi, U)
        if j > 1:
            add(ex, f"line:{x}", inc - B * t)
        add(ex, f"pos:{x}", B * (s - d))
        for q in range(max(j - 1, 1), K - 1):
            src = l == q
            tgt = (l == q + 1) & B
            add(ex, f"in:{x}:{q}", (B * (s - t) + inc) * src - j * tgt)
            add(ex, f"old:{x}:{q}", (B * (l - d)) * src - (q + 1 - j) * tgt)
            for a in range(1, 4):
                add(
                    ge,
                    f"order:{x}:{q}:{a}",
                    (B * (s - t) + inc) * src * (k < a) - j * (tgt & (k < a)),
                )
        for j0 in range(1, J):
            add(ge, f"height:{x}:{j0}", B * (j * (h >= j0) - l * (h == j0)))
        if not directional:
            continue
        for q in range(max(j - 1, 1), min(K - 1, 6)):
            src = l == q
            tgt = (l == q + 1) & B
            for bi in bits(x):
                pp = {(b[x], b[bi]) for b in auto}
                if bi > min(y for z, y in pp if z == x):
                    continue
                Dm = M | (31 ^ (X | A))
                sr = sum(((X | v) == z) * ((Dm & v) == 0) for z, v in pp) * src
                tg = sum((X == z) * 1 for z, v in pp) * tgt
                add(ex, f"p:{x}:{q}:{bi}", sr - tg)
                for z in range(1, 3):
                    add(ge, f"ph:{x}:{q}:{bi}:{z}", sr * (h >= z + 1) - tg * (h >= z))
                for z in range(1, 3):
                    add(ge, f"pk:{x}:{q}:{bi}:{z}", sr * (k <= z) - tg * (k <= z))
    # label-specific Hall and ranks
    Dm = M | (31 ^ (X | A))
    for a in range(1, 32):
        V = orbit(a)
        if V[0] != a:
            continue
        L = a.bit_count()
        if L == 2:
            val = sum(2 * ((X & v) == 0) - ((Dm & v) == v) for v in V)
            add(ge, f"plane:{a}", val, 2 * len(V))
        if 2 <= L < 5:
            for j in range(1, min(3, L)):
                val = 0
                for v in V:
                    k0 = bc[Dm & v]
                    val += (
                        np.minimum(k0, j)
                        - (L - bc[X & v]) * (k0 < j)
                        - bc[Dm & (31 - X) & v] * (k0 == j)
                    )
                add(ge, f"rank:{a}:{j}", val, -L * len(V))
    if use_short:
        add(ge, "short", -1 * (l <= 3), 47)
    N = len(ix)
    eq = names[:neq] + exnames
    ineq = names[neq:] + genames
    F = F[:, np.r_[ix, -1]]
    E = sp.vstack([F[:neq], sp.vstack(ex)])
    b = np.r_[c[:neq], np.zeros(len(ex))]
    G = -sp.vstack([F[neq:], sp.vstack(ge)])
    g = np.zeros(G.shape[0])
    delta = (
        0
        if sm is None
        else ((X & sm) == X) * (l <= jump) * np.maximum(0, jump - l + 1 - h) * (k + d)
    )
    w = np.r_[Q[ix] + delta, 0.5 + bonus]
    R = sp.csr_matrix(np.c_[levels[:, ix], np.zeros(P)])
    E = sp.block_diag((E, sp.csr_matrix((0, 2 * P))), format="csr")
    E = sp.vstack([E, sp.hstack((R, -sp.eye(P), sp.csr_matrix((P, P))))], format="csr")
    b = np.r_[b, np.zeros(P)]
    G = sp.hstack((G, sp.csr_matrix((len(g), 2 * P))), format="csr")
    tangents = np.tile(np.arange(1, 9)[:, None] * 0.125, (1, P))
    bounds = [(0, None)] * N + [(1 / m1, 1 / m0)] + [(0, None)] * (2 * P)
    for it in range(limit):
        a = sp.vstack([sp.hstack((sp.diags(row), -sp.eye(P))) for row in tangents])
        G1 = sp.vstack((G, sp.hstack((sp.csr_matrix((a.shape[0], len(w))), a))))
        sol = linprog(
            np.r_[w, np.zeros(P), np.ones(P)],
            A_ub=G1,
            b_ub=np.r_[g, tangents.ravel() ** 2 / 2],
            A_eq=E,
            b_eq=b,
            bounds=bounds,
            method="highs-ds",
        )
        if sol.status == 2:
            return ("infeas", N)
        if not sol.success:
            return ("ERR", sol.message)
        y = sol.x[-2 * P : -P]
        m = 1 / sol.x[N]
        lo = sol.fun - 2
        hi = w @ sol.x[: len(w)] + y @ y / 2 - 2
        if lo > 0.00025 or hi - lo < 0.00002 or directional and hi < 0:
            break
        tangents = np.vstack([tangents, y])
    U = 1000000
    D = 2 * U**2
    W = {
        key: round(float(price) * D)
        for key, price in zip(
            eq + ineq,
            np.r_[sol.eqlin.marginals[:-P], -sol.ineqlin.marginals[: len(ineq)]],
            strict=True,
        )
    }
    Xs = [max(0, round(float(x) * U)) for x in -sol.eqlin.marginals[-P:]]
    W["mass"] -= 60000000
    for j in range(1, p + 1):
        W[f"P{j}"] += 5000
        for a in range(1, J):
            W[f"Z{j}.{a}"] += 5000
    W = {key: v for key, v in W.items() if v}
    # integer check of locally used endpoint columns
    priceA = E[:-P, : N + 1].T @ np.array([W.get(key, 0) for key in eq], dtype=np.int64)
    priceB = G[: len(ineq), : N + 1].T @ np.array(
        [W.get(key, 0) for key in ineq], dtype=np.int64
    )
    cost = D * (Q[ix] + delta) + 2 * U * (levels[:, ix].T @ np.array(Xs))
    gap = min(cost - priceA[:-1] + priceB[:-1])
    if gap < -10:
        raise ValueError("gap", i, gap)
    g = W["mass"] - 4 * U**2 - sum(x * x for x in Xs)
    B = int(round(priceA[-1] - priceB[-1])) - U**2
    lb = max(m0, B // g + 1) if g > 0 else m0
    ub = min(m1, (-B - 1) // (-g)) if g < 0 else m1
    data = dict(
        sm=sm,
        jump=jump,
        T=T,
        K=K,
        J=J,
        X=Xs,
        weights=W,
        G=g,
        B=B,
        maxm=m1,
        lo=lb,
        hi=ub,
    )
    if not directional:
        data.pop("sm")
        data.pop("jump")
    return data, float(lo), float(hi), m


def masks(T):
    auto = [a for a in PERM if all(a[x] in T for x in T)]
    return [sm for sm in range(32) if all(a[sm] >= sm for a in auto)]


def search(i):
    T = complexes(5)[i]
    p = max(x.bit_count() for x in T)
    top = {3: 160, 4: 266}[p]
    out = []
    for bonus in [0, -15, 75]:
        res = run(i, 10, 5, 19, top, limit=8, bonus=bonus, directional=False)
        if isinstance(res[0], str):
            break
        d = res[0]
        if d["lo"] <= d["hi"] and d["G"] * d["lo"] > d["B"]:
            out.append(d)
        ms = [
            m
            for m in range(19, top + 1)
            if not any(d["lo"] <= m <= d["hi"] for d in out)
        ]
        if not ms:
            break
    ms = [
        m for m in range(19, top + 1) if not any(d["lo"] <= m <= d["hi"] for d in out)
    ]
    if ms:
        m0, m1 = min(ms), max(ms)
        kk = 9 if p == 3 else 10
        for sm in [None] + masks(T):
            if sm == 0 and p == 3 and m0 >= 41:
                continue
            intervals = [(m0, m1, False)]
            if i == 167 and sm == 1:
                intervals = [(m0, 56, True), (57, m1, False)]
            if sm == 0 and i in (176, 177, 178):
                intervals = [(19, 266, False)]
            for lo, hi, use_short in intervals:
                a = run(i, kk, 5, m0=lo, m1=hi, sm=sm, use_short=use_short)
                ok = type(a[0]) == dict and a[1] > 0.00005
                if not ok and p == 4 and type(a[0]) == dict and a[1] > -0.03:
                    a = run(i, 13, 5, m0=lo, m1=hi, sm=sm)
                    ok = type(a[0]) == dict and a[1] > 0.00005
                if not ok:
                    need(sm is None, i, sm, lo, hi)
                    break
                d = a[0]
                need(d["lo"] == lo and d["hi"] == hi)
                out.append(d)
            if sm is None and ok:
                break
    for d in out:
        # Project small negative roundoff to zero on zero-RHS inequalities.
        w = d["weights"]
        for k in list(w):
            if w[k] < 0 and (
                k.startswith(
                    ("height:", "order:", "pk:", "ph:", "rise", "ord", "D", "Z", "Eo")
                )
                or k[0] in "UE"
                and k.count(".") >= 2
            ):
                del w[k]
        test(d)
    order = lambda d: (d.get("sm") if d.get("sm") is not None else -1, d["lo"])
    out.sort(key=order)
    from verify import coverage

    need(not coverage(i, out)[-1], i)
    dest = Path("trial")
    dest.mkdir(exist_ok=True)
    (dest / f"{i}.json").write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")
    print(i, len(out), "checked", flush=True)


if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        search(i)
