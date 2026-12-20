"""Independent finite test of the formulas in Wilf/Six/Charge.

Expand the sparse rows into a Plan. Check the normalization and price on
every labeled support and missing set, without symmetry pruning. A single
minimum over feasible masses is shared by the missing sets with identical
counts. No solver or external Python packages are needed.

This script is for validation. Its output is never imported as a proof.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
import json
from pathlib import Path
import re

from entries import PERMS


ROOT = Path(__file__).resolve().parents[1]
DIR = (1, 2, 4, 8, 16)
BITS = [tuple(i for i in DIR if i & x) for x in range(32)]
SIZE = [len(v) for v in BITS]
CREDIT = 2 * 10**6
DEPTH = 2 * 10**12


def require(test, *msg):
    if not test:
        raise ArithmeticError(msg)


def records():
    cert = ROOT / "research/r46/cert"
    for path in sorted(cert.glob("*.json"), key=lambda f: int(f.stem)):
        for i, d in enumerate(json.loads(path.read_text())):
            yield int(path.stem), i, d
    for p in (3, 4):
        yield 0, p, json.loads((ROOT / f"research/r45/s{p}.json").read_text())


class Plan:
    def __init__(self, data):
        self.data = data
        self.J = data["J"]
        self.K = data["K"]
        require(self.J == 5)
        if "T" in data:
            self.F = data["T"]
            self.p = max(SIZE[z] for z in self.F)
            self.hi = data["hi"]
        else:
            self.p = data["p"]
            self.F = [z for z in range(1, 32) if SIZE[z] <= self.p]
            self.hi = {3: 163, 4: 304}[self.p]
        self.light = data.get("sm")
        self.mass = data["weights"]["mass"]
        self.big = 31 ^ self.light if self.light is not None else 0
        self.income = list(accumulate(sorted(data["X"], reverse=True), initial=0))
        self.base = Counter()
        self.jumps = defaultdict(list)
        self.faces = Counter()
        self.ranks = []
        self.planes = []
        self.rise = Counter()
        self.short = 0
        self.compile()

    def compile(self):
        # q = 0 in the sparse storage below denotes a length-independent
        # component, which is added exactly once even at the origin.
        group = [a for a in PERMS if sorted(a[x] for x in self.F) == self.F
                 and (self.light is None or a[self.light] == self.light)]
        w = Counter()
        for key, v in self.data["weights"].items():
            if ":" not in key:
                w[key] = v
                continue
            tag, *parts = key.split(":")
            x, *rest = map(int, parts)
            if tag in {"p", "ph", "pk"}:
                q, i, *tail = rest
                for z, b in {(a[x], a[i]) for a in group}:
                    w[tag, z, q, b, *tail] += v
            else:
                for z in {a[x] for a in group}:
                    w[tag, z, *rest] += v

        def add(key, j, a, v):
            if v:
                require(v > 0, key, v)
                self.jumps[key].append((j, a, v))

        cuts = defaultdict(list)
        for key, v in w.items():
            if isinstance(key, tuple):
                tag, x, *args = key
                if tag == "rank":
                    self.ranks.append((x, args[0], v))
                elif tag == "plane":
                    self.planes.append((x, v))
                elif tag == "face":
                    require(x in self.F)
                    self.faces[x] += v
                else:
                    require(tag in {"line", "pos", "height", "in", "old",
                                    "order", "p", "ph", "pk"}, tag)
                continue
            part = re.fullmatch(r"(D|Eo|Do)(\d+)\.(\d+)\.(\d+)\.(\d+)", key)
            if part:
                tag, s, q, a, j = part.groups()
                cuts[int(s), int(q)].append((tag, int(a), int(j), v))
            elif key.startswith("rise"):
                q, j = map(int, key[4:].split("."))
                require(q >= 1 and 1 <= j <= self.J and v >= 0)
                self.rise[q, j-1] += v
            elif key == "short":
                require(self.hi <= 56 and v >= 0)
                self.short = v
            else:
                require(key in {"one", "axes", "mass", "shift"} or
                        re.fullmatch(r"(?:order|ord|E|U|P|L|Z)[\d.]+", key), key)

        for a in range(1, 5):
            v = w["shift" if a == 1 else f"order{a}"]
            if v:
                self.ranks.append((31, a, v))
        for z, a, v in self.ranks:
            require(v >= 0 and a >= 1)
        for z, v in self.planes:
            require(SIZE[z] == 2 and v >= 0)
        for z in self.F:
            s = SIZE[z]
            if s == 1:
                self.faces[z] += w["one"]
            self.base[0, z, 0] = w[f"P{s}"] + w["pos", z]
            for j in range(1, self.J):
                add((0, z, 0), j, 5, w[f"Z{s}.{j}"] + w["height", z, j])
            for i in BITS[z]:
                self.base[i, z, 0] = (-w["axes"] if s == 1 else w[f"L{s-1}"]) + w["line", z]
            for q in range(max(s-1, 1), self.K-1):
                old = (0, z, q)
                e = f"E{s}.{q}"
                u = f"U{s}.{q}"
                self.base[old] = w["old", z, q] - w[u]
                for j in range(1, self.J):
                    self.base[old] -= w[f"{u}.{j}"]
                    add(old, j, 5, w[f"{u}.{j}"])
                for tag, a, j, v in cuts[s, q]:
                    if tag != "Do":
                        add(old if tag == "D" else (-1, z, q), j, a, v)
                for i in BITS[z]:
                    edge = (i, z, q)
                    self.base[edge] = w["in", z, q] + w["p", z, q, i] - w[e] - w[u]
                    for j in range(1, self.J):
                        delta = w[f"{e}.{j}"] + w[f"{u}.{j}"]
                        self.base[edge] -= delta
                        add(edge, j, 5, delta + w["ph", z, q, i, j])
                    for a in range(6):
                        delta = w[f"ord{q}.{a+1}"] + w["order", z, q, a+1]
                        add(edge, 0, a, delta + w["pk", z, q, i, a])
                    for tag, a, j, v in cuts[s, q]:
                        if tag == "Do":
                            add(edge, j, a, v)

    def rate(self, i, z, q, h, k):
        def read(key):
            return self.base[key] + sum(v for j, a, v in self.jumps.get(key, ())
                                        if j <= h and k <= a)
        return read((i, z, 0)) + (read((i, z, q)) if q and q < self.K-1 else 0)

    def correction(self):
        start = sum(self.rate(i, i, 0, self.J, 0) + self.rate(-1, i, 0, self.J, 0)
                    for i in DIR)
        floor = sum(self.faces.values()) + sum(SIZE[z]*v for z, a, v in self.ranks)
        floor -= 2*sum(v for z, v in self.planes) + 47*self.short
        if "T" in self.data:
            offset = self.mass - 10**12 - self.data["B"]
        else:
            w = Counter(self.data["weights"])
            offset = 5*sum(w[key] for key in ("one", "axes", "shift", "order2", "order3", "order4"))
        return offset + start - floor

    def fixed(self, x, miss):
        price = 0
        for z, a, v in self.ranks:
            n = z & miss
            if SIZE[n] < a:
                sub = SIZE[z & ~x]
            elif SIZE[n] == a:
                sub = SIZE[n & ~x]
            else:
                sub = 0
            price += v * (min(a, SIZE[n]) - sub)
        for z, v in self.planes:
            price += v * (2*(x & z == 0) - (miss & z == z))
        return price

    def ceiling(self, s):
        return max((n for n in range(s, self.hi)
                    if n < 2 or 6*(1 << s)*(n-s+2)*(n-2) < 4*self.hi*(n-1)),
                   default=s-1)


    def check(self):
        require(self.correction() == 0, self.correction())
        rate = lru_cache(None)(self.rate)
        best = None
        total = 0
        count = 0
        p = self.p
        for x in self.F:
            s = SIZE[x]
            allowed = sum(i for i in DIR if not x & i and x+i in self.F)
            rise = min(self.J, max(SIZE[z]-s for z in self.F if z & x == x))
            cap = self.ceiling(s)
            local = {}

            def rows(k, t, face, blocked):
                big = self.big & x
                for l in range(s + (not face), cap+1):
                    bmin = l if big == x else SIZE[big]
                    if bmin >= p and (l != p or k != 5):
                        continue
                    if l >= p and bmin >= p-1 and not blocked:
                        continue
                    for h in range(int(k != 5), (0 if k == 5 else min(self.J, cap-l))+1):
                        if l == s and h < rise:
                            continue
                        depth = max(h, p+1-l) if self.light is not None and not big else h
                        prev = h if h == self.J else max(0, h-1)
                        recv = sum(rate(i, x, l-1, h, k) for i in BITS[x])
                        recv += (l-s)*rate(0, x, l-1, h, k) + (2*s-l)*rate(-1, x, l-1, h, k)
                        vertex = self.mass + self.faces[x]*(l == s) - self.short*(l <= 3)
                        vertex += sum(s*self.rise[l-1, j]*(j <= h) - self.rise[l, j]*(j+1 <= h)
                                      for j in range(self.J))
                        old = rate(0, x, l, prev, k)
                        lo, hi = (l if t == s else t), (l-s+t if t else 0)
                        gap = min(DEPTH*depth*(k+d) +
                                  CREDIT*self.income[min(k+d, len(self.income)-1)] - (l-d)*old
                                  for d in range(lo, hi+1))
                        out = tuple(rate(i, x | i, l, prev, k) +
                                    (rate(-1, x | i, l, prev, k) if not x & i else 0)
                                    if (x | i) in self.F else 0 for i in DIR)
                        yield l, h, gap + recv - vertex, out, hi-lo+1

            for miss in range(32):
                fresh = 31 & ~(x | miss)
                if fresh & ~allowed:
                    continue
                fixed = self.fixed(x, miss)
                key = SIZE[miss], SIZE[miss & x], fresh == allowed, not self.big & ~miss
                if key not in local:
                    local[key] = list(rows(*key))
                ids = tuple(j for j in range(5) if not miss & (1 << j))
                for l, h, budget, out, n in local[key]:
                    gap = budget - fixed - sum(out[j] for j in ids)
                    require(gap >= 0, x, miss, l, h, gap)
                    if best is None or gap < best:
                        best = gap
                    total += 1
                    count += n
        rate.cache_clear()
        require(total)
        return total, count, best


if __name__ == "__main__":
    totals = Counter()
    for family, index, data in records():
        plan = Plan(data)
        try:
            rows, checks, margin = plan.check()
        except ArithmeticError as error:
            raise ArithmeticError(f"family={family} index={index}", error) from error
        totals["records"] += 1
        totals["rows"] += rows
        totals["checks"] += checks
        if totals["records"] % 40 == 0:
            print(dict(totals), flush=True)
        totals["tight"] += margin == 0
    require(totals["records"] == 568)
    print("All corrections are zero. No negative local margin.", dict(totals))
