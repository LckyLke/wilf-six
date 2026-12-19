"""Exhaustive coverage and independent price checks, using Python integers."""

from collections import Counter
import json
from pathlib import Path
from itertools import combinations
import os
import runpy
from multiprocessing import Pool
import sys
from basic import need
from check import PERM, KEYS, test
from short import check_short


def previous():
    # Keep the junctions with the earlier comparisons explicit.
    r39 = Path("../r39")
    r45 = Path("../r45")
    large = runpy.run_path(str(r39 / "check.py"))["check"]
    d = json.loads((r39 / "n5.json").read_text())
    need(d["n"] == 5)
    checked, tails, least, G, B, *_ = large(**d)
    need(G > 0 and 299 * G > B)
    print("Round 39, m >= 299, profiles and increments", checked, tails, flush=True)
    bounded = runpy.run_path(str(r45 / "check.py"))["check"]
    for p, start in enumerate((19, 19, 161, 267, 19), 1):
        for case in [1, 2, 3] if p == 2 else [None]:
            name = f"s{p}" if case is None else f"s{p}-{case}"
            d = json.loads((r45 / (name + ".json")).read_text())
            need(
                (d["n"], d["p"], d.get("case"), d["m0"], d["m1"])
                == (5, p, case, start, 298)
            )
            profiles, _, G, B, _ = bounded(**d)
            need(G * start > B and G * 298 > B)
            print(
                "Round 45, class, first m, last m, profiles",
                name,
                start,
                298,
                profiles,
                flush=True,
            )

    # The formal reduction uses slightly different endpoints.
    # Reuse the same prices, recomputing the domain from each new upper bound.
    for p, lo, hi in [(3, 161, 163), (4, 267, 304)]:
        data = json.loads((r45 / f"s{p}.json").read_text())
        need(data["m0"] == lo and data["p"] == p)
        data["m1"] = hi
        profiles, least, G, B, caps = bounded(**data)
        need(G * lo > B and G * hi > B and least >= 0)
        print(
            "Lean reduction, p, first m, last m, profiles, min gap, caps",
            p, lo, hi, profiles, least, caps, flush=True,
        )


def subsets(L):
    for i in range(len(L) + 1):
        yield from combinations(L, i)


def next_faces(F, k):
    return [
        x
        for x in range(1, 32)
        if x.bit_count() == k and all(x - i in F for i in KEYS if i & x)
    ]


def families():
    # Labeled families with no five-face and at least one triple.
    for e in subsets(next_faces(KEYS, 2)):
        base = KEYS + list(e)
        for t in subsets(next_faces(base, 3)):
            if not t:
                continue
            core = base + list(t)
            for q in subsets(next_faces(core, 4)):
                yield tuple(sorted(core + list(q)))


def coverage(f, data):
    need(data, f)
    T = tuple(data[0]["T"])
    p = max(x.bit_count() for x in T)
    top = {3: 160, 4: 266}[p]
    maps = {tuple(sorted(a[x] for x in T)) for a in PERM}
    autom = [a for a in PERM if tuple(sorted(a[x] for x in T)) == T]
    todo = [set(range(19, top + 1)) for _ in range(32)]
    for d in data:
        need(tuple(d["T"]) == T, f)
        masks = range(32) if d.get("sm") is None else {a[d["sm"]] for a in autom}
        for v in masks:
            todo[v].difference_update(range(d["lo"], d["hi"] + 1))
    # For p=3 and no small letter the length is at most three.
    # This never covers all residues for m >= 41 by short.py.
    shorts = len(todo[0] & set(range(41, top + 1))) if p == 3 else 0
    if p == 3:
        todo[0].difference_update(range(41, top + 1))
    missing = [
        (i, min(t), max(t))
        for i, t in enumerate(todo)
        if t
    ]
    return p, maps, shorts, missing


def price_check(path):
    data = json.loads(path.read_text())
    res = [test(d) for d in data]
    return int(path.stem), len(res), sum(x[0] for x in res), min(x[1] for x in res)


def verify(scan_only=False):
    paths = sorted(Path("cert").glob("*.json"), key=lambda f: int(f.stem))
    classes = Counter()
    labeled = Counter()
    shortcases = Counter()
    observed = set()
    incomplete = 0
    for f in paths:
        data = json.loads(f.read_text())
        p, maps, shorts, missing = coverage(f, data)
        need(observed.isdisjoint(maps), f)
        observed.update(maps)
        if missing:
            print("UNCOVERED", f.stem, missing, flush=True)
            incomplete += 1
        classes[p] += 1
        labeled[p] += len(maps)
        if shorts:
            shortcases[p] += 1
    full = set(families())
    need(full == observed, len(observed), len(full))
    for p in (3, 4):
        print(
            f"p={p}, {labeled[p]} labeled families in {classes[p]} classes, "
            f"{shortcases[p]} classes use the short sumset check."
        )
    if scan_only:
        print("Coverage scan only. Incomplete classes", incomplete)
        return
    need(incomplete == 0)
    previous()
    print("Short sumset check passed on", check_short(), "normalized sets.", flush=True)
    print("class certificates profiles min_local_gap", flush=True)
    sums = [0, 0]
    with Pool(int(os.environ.get("CHECK_WORKERS", "2"))) as pool:
        for i, k, a, b in pool.imap(price_check, paths):
            print(i, k, a, b, flush=True)
            sums[0] += k
            sums[1] += a
    print("All checks passed.", sums[0], "certificates,", sums[1], "profiles.")


if __name__ == "__main__":
    os.chdir(Path(__file__).parent)
    verify(sys.argv[1:] == ["--scan-only"])
