"""Static orbit criterion versus exhaustive additive-closure simulation.
Python 3.10+, no dependencies. Run: python jiklim_orbit_check.py --genus 17
"""
import argparse

def layers(n):
    layer = [frozenset()]
    for g in range(n + 1):
        yield g, layer
        if g == n:
            break
        nxt = []
        for G in layer:
            F = max(G, default=-1)
            m = next(x for x in range(1, F + 3) if x not in G)
            for x in range(max(1, F + 1), F + m + 1 if F >= 0 else 2):
                if not any(a not in G and x - a not in G
                           for a in range(m, x // 2 + 1)):
                    nxt.append(G | {x})
        layer = nxt

def static_orbit_ok(G, k):
    """Input: valid gap set G, 2 <= k <= |G|."""
    q = len(G) - k + 1
    A = sorted(G, reverse=True)[:k - 1]
    p = [x for x in range(1, q + 1) if x not in G]
    h = sorted((x for x in G if x > q and x not in A), reverse=True)
    assert len(p) == len(h)
    P = {x: i + 1 for i, x in enumerate(p)}
    H = {x: i + 1 for i, x in enumerate(h)}
    for i, f in enumerate(h[:k - 2], 1):
        for y in A:
            d = y - f
            if (d not in G and P.get(d, i + 1) > i) or (d in H and H[d] <= i):
                return False
    return True

def full_orbit_ok(G, k):
    q = len(G) - k + 1
    while True:
        m = next(x for x in range(1, len(G) + 2) if x not in G)
        if m > q:
            return True
        f = sorted(G, reverse=True)[k - 1]
        G = (G - {f}) | {m}
        if any(a not in G and y - a not in G
               for y in G for a in range(1, y // 2 + 1)):
            return False

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--genus", type=int, default=17)
    args = parser.parse_args()
    total = valid = 0
    for g, layer in layers(args.genus):
        for G in layer:
            for k in range(2, g + 1):
                answer = static_orbit_ok(G, k)
                assert answer == full_orbit_ok(G, k), (G, k, answer)
                total += 1
                valid += answer
        print(f"genus={g:2d} semigroups={len(layer):6d} "
              f"cumulative_tests={total:8d} stable={valid:8d}", flush=True)
    print(f"All {total} tests agreed.")

if __name__ == "__main__":
    main()
