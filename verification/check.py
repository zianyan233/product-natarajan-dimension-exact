#!/usr/bin/env python3
"""Exact, independent finite replay; only tuples, sets, and integer counts."""
from functools import cache
from itertools import combinations, product


@cache
def has_box(traces, n):
    """Decide if a finite list of n-coordinate traces contains a 2^n box."""
    if not traces or len(traces) < (1 << n):
        return False
    if n == 0:
        return True
    by_first = {}
    for row in traces:
        by_first.setdefault(row[0], set()).add(row[1:])
    return any(
        has_box(frozenset(a & b), n - 1) for a, b in combinations(by_first.values(), 2)
    )


@cache
def dimension(cls):
    width = len(next(iter(cls)))
    for size in range(width, -1, -1):
        for ix in combinations(range(width), size):
            if has_box(frozenset(tuple(f[i] for i in ix) for f in cls), size):
                return size
    raise AssertionError("nonempty class must shatter the empty set")


@cache
def pinned(cls):
    return max(
        dimension(frozenset(g for g in cls if g[i] == f[i]))
        for f in cls for i in range(len(f))
    )


def classes(width, labels):
    words = tuple(product(range(labels), repeat=width))
    for k in range(1, len(words) + 1):
        yield from map(frozenset, combinations(words, k))


def product_dimension(f, g):
    cls = frozenset(tuple(product(x, y)) for x, y in product(f, g))
    return dimension(cls)


def full(d, extra_pin):
    return frozenset(x + (0,) * max(extra_pin, 1 - d) for x in product(range(2), repeat=d))


def check(f, g):
    a, b, p, q = dimension(f), dimension(g), pinned(f), pinned(g)
    actual = product_dimension(f, g)
    assert max(0, a - 1) <= p <= a
    assert max(0, b - 1) <= q <= b
    assert actual == max(a, b, p + q), (f, g, a, b, p, q, actual)
    return actual


def main():
    binary = tuple(classes(2, 2))
    ternary = tuple(classes(2, 3))
    for f, g in product(ternary, binary):
        check(f, g)
    print(f"{len(ternary) * len(binary)} exact pairs: all nonempty classes on two "
          "inputs, with three left and two right labels")
    has_box.cache_clear()
    dimension.cache_clear()
    pinned.cache_clear()

    for d, e in [(0, 3), (1, 1), (1, 3), (2, 2), (3, 3)]:
        seen = {check(full(d, l), full(e, r)) for l, r in product(range(2), repeat=2)}
        low = max(d, e, max(0, d - 1) + max(0, e - 1))
        assert seen == set(range(low, d + e + 1))
        print(f"dimensions ({d}, {e}): exact witnessed product sizes {sorted(seen)}")

    f = full(2, 0)
    g = full(2, 1)
    assert check(f, f) == 2 and check(f, g) == 3 and check(g, g) == 4
    print("same marginal dimensions (2, 2), all three different product dimensions verified")
    print("PASS")


if __name__ == "__main__":
    main()
