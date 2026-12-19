"""Exact integer checks. No external solver and no NumPy."""

import json
from itertools import permutations, accumulate
from pathlib import Path
from functools import lru_cache
from collections import Counter
from basic import basic, need, U, D
import sys

KEYS = [1 << i for i in range(5)]
PERM = [
    [sum(1 << p[i] for i in range(5) if (x >> i) & 1) for x in range(32)]
    for p in permutations(range(5))
]


def sub(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def test(data):
    T = tuple(data["T"])
    p = max(x.bit_count() for x in T)
    top = {3: 160, 4: 266}[p]
    need(all(k in T for k in KEYS), T)
    need(all(b in T for x in T for b in sub(x) if b), T)
    need(list(T) == sorted(set(T)) and 0 not in T and max(T) <= 31, T)
    K, J, X, w = data["K"], data["J"], data["X"], data["weights"]
    need(type(K) == type(J) == int and K > 5 and J >= 2)
    need(
        all(type(v) == int for v in w.values())
        and all(type(v) == int and v >= 0 for v in X)
    )
    base, R = basic(
        K, J, {key: v for key, v in w.items() if ":" not in key and key != "short"}
    )
    short = w.get("short", 0)
    need(short >= 0 and (not short or data["hi"] <= 56))
    R -= 47 * short
    sm = data.get("sm")
    jump = data.get("jump", p)
    need(jump == p and (sm is None or type(sm) == int and 0 <= sm < 32))
    big = 0 if sm is None else 31 - sm
    auto = [
        a
        for a in PERM
        if tuple(sorted(a[x] for x in T)) == T and (sm is None or a[sm] == sm)
    ]

    def orb(x):
        return sorted(set(a[x] for a in auto))

    label = {x: orb(x)[0] for x in T}
    # Assign coefficients on each orbit, independently check the summation signs.
    price = Counter()
    for key, v in w.items():
        if ":" not in key:
            continue
        tag, X0, *fields = key.split(":")
        x = int(X0)
        need(0 < x < 32 and x == orb(x)[0], key)
        j = x.bit_count()
        f = tuple(map(int, fields))
        if tag in ("rank", "plane"):
            need(v >= 0)
            if tag == "plane":
                need(j == 2 and f == (), key)
                R -= 2 * v * len(orb(x))
            else:
                need(2 <= j < 5 and len(f) == 1 and 1 <= f[0] < j, key)
                R += j * v * len(orb(x))
        else:
            need(x in T, key)
            if tag in ("line", "pos", "face"):
                need(f == () and (tag != "line" or j >= 2), key)
                if tag == "face":
                    R += v * len(orb(x))
            elif tag == "height":
                need(len(f) == 1 and 1 <= f[0] < J and v >= 0, key)
            elif tag in ("in", "old"):
                need(len(f) == 1 and max(1, j - 1) <= f[0] <= K - 2, key)
            elif tag in ("p", "ph", "pk"):
                q, i, *rest = f
                need(i in KEYS and (i & x) and max(1, j - 1) <= q <= K - 2, key)
                if tag == "p":
                    need(not rest, key)
                else:
                    need(v >= 0 and len(rest) == 1 and 1 <= rest[0] <= 2, key)
                    if tag == "ph":
                        need(rest[0] < J, key)
                for z, b in set((a[x], a[i]) for a in auto):
                    price[(tag, z, q, b, *rest)] += v
                continue
            else:
                need(
                    tag == "order"
                    and len(f) == 2
                    and max(1, j - 1) <= f[0] <= K - 2
                    and 1 <= f[1] <= 3
                    and v >= 0,
                    key,
                )
        for z in orb(x):
            price[(tag, z) + f] += v
    G = w["mass"] - 4 * U * U - sum(z * z for z in X)
    B = w["mass"] - U * U - R
    lo, hi = data["lo"], data["hi"]
    need(
        type(lo) == type(hi) == int
        and 19 <= lo <= hi <= top
        and hi <= data["maxm"] <= top
    )
    need(
        G == data["G"] and B == data["B"] and G * lo > B and G * hi > B, (G, B, lo, hi)
    )
    limits = {}
    for s in range(1, p + 1):
        possible = [
            z
            for z in range(s, hi)
            if 6 * (1 << (s - 1)) * (z - s + 2) * (max(1, z - 1) - 1)
            < 2 * hi * max(1, z - 1)
        ]
        limits[s] = max(possible, default=s - 1)
    gains = list(accumulate(X, initial=0))

    @lru_cache(None)
    def incoming(x, l, k):
        return price["in", x, l] + sum(price["order", x, l, a] for a in range(k + 1, 4))

    @lru_cache(None)
    def marked(z, i, q, k, h):
        if q < 1 or q > K - 2:
            return 0
        out = price["p", z, q, i]
        for u in (1, 2):
            if h >= u:
                out += price["ph", z, q, i, u]
            if k <= u:
                out += price["pk", z, q, i, u]
        return out

    @lru_cache(None)
    def local(x, t, r, h, l):
        s = x.bit_count()
        k = t + r
        y = price["face", x] * (s == l) - price["line", x] * t
        y += sum(
            price["height", x, j] * (s * (h >= j) - l * (h == j)) for j in range(1, J)
        )
        y += incoming(x, l, k) * (s - t) - incoming(x, l - 1, k) * s
        y -= price["old", x, l - 1] * (l - s)
        # terms depending on d are minimized over all possible d
        best = None
        for d in range(l if t == s else t, (l - s + t if t else 0) + 1):
            b = k + d
            low = max(h, jump + 1 - l) if sm is not None and x & big == 0 else h
            g = (
                D * low * b
                + 2 * U * gains[min(b, len(X))]
                - base(s, l, h, t, r, d)
                + short * (l <= 3)
            )
            g -= price["pos", x] * (s - d) + price["old", x, l] * (l - d)
            if best is None or g < best:
                best = g
        return best - y

    total = 0
    least = None
    for x in T:
        if label[x] != x:
            continue
        s = x.bit_count()
        allowed = sum(i for i in KEYS if not x & i and x + i in T)
        rise = max((z ^ x).bit_count() for z in T if z & x == x)
        stabilizer = [a for a in auto if a[x] == x]
        for fresh in sub(allowed):
            if any(a[fresh] < fresh for a in stabilizer):
                continue
            children = [x + i for i in KEYS if fresh & i]
            r = 5 - s - fresh.bit_count()
            for old in sub(x):
                if any(a[old] < old for a in stabilizer if a[fresh] == fresh):
                    continue
                t = old.bit_count()
                k = t + r
                miss = old | (31 ^ (x | fresh))
                fixed = sum(price["line", z] for z in children)
                for v in range(1, 32):
                    d = (miss & v).bit_count()
                    fixed += price["plane", v] * (2 * (x & v == 0) - (v & miss == v))
                    for a in range(1, v.bit_count()):
                        fixed += price["rank", v, a] * (
                            min(a, d)
                            - (v & ~x).bit_count() * (d < a)
                            - (v & ~x & miss).bit_count() * (d == a)
                        )
                for l in range(s, limits[s] + 1):
                    if l == s and fresh != allowed:
                        continue
                    if sm is not None:
                        zmin = l if (x & big) == x else (x & big).bit_count()
                        if zmin >= jump and (l > jump or k < 5):
                            continue
                        if l >= jump and zmin >= jump - 1 and (big & ~miss):
                            continue
                    y = fixed + sum(incoming(z, l, k) for z in children)
                    for h in range(min(J, limits[s] - l) + 1):
                        if (h == 0) != (k == 5) or l == s and h < min(J, rise):
                            continue
                        gap = local(x, t, r, h, l) - y
                        if l < K:
                            for i in KEYS:
                                if i & x:
                                    gap += marked(x, i, l - 1, k, h)
                                if not (i & miss):
                                    gap -= marked(x | i, i, l, k, h - 1)
                        need(gap >= 0, "price", x, fresh, old, l, h, gap)
                        if least is None or gap < least:
                            least = gap
                        total += 1
    need(total > 0, T)
    return total, least


if __name__ == "__main__":
    for f in sys.argv[1:]:
        for d in json.loads(Path(f).read_text()):
            print(f, d["lo"], d["hi"], *test(d), flush=True)
