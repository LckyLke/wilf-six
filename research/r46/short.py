"""Verify that three-fold sums of six residues cannot cover Z/m for m>=41."""

from itertools import combinations
from math import gcd, comb
from basic import need


def check_short():
    need(comb(8, 3) == 56)
    count = 0
    for m in range(41, 57):
        mask = (1 << m) - 1
        high = 0
        # Translate a pair (minimum gcd of a difference with m)
        # to start at zero, multiply by a unit to make the other entry d.
        # All remaining entries are >=d+1 and both distances to 0,d
        # must have gcd at least d.
        for d in range(1, m // 6 + 1):
            if m % d:
                continue
            entries = [
                x for x in range(d + 1, m) if gcd(x, m) >= d and gcd(x - d, m) >= d
            ]
            for a, b, c, e in combinations(entries, 4):
                count += 1
                S = 1 + (1 << d) + (1 << a) + (1 << b) + (1 << c) + (1 << e)
                for _ in range(2):
                    T = S | (S << d) | (S << a) | (S << b) | (S << c) | (S << e)
                    S = (T & mask) | (T >> m)
                high = max(high, S.bit_count())
        need(0 < high < m and high <= 48, m, high)
    return count


if __name__ == "__main__":
    print("Short sumset check passed on", check_short(), "normalized sets.")
