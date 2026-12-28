"""Independent finite oracle. Complete missing responses and count response profiles."""
from functools import lru_cache
from collections import Counter
from itertools import product
import json


def check(ok, *info):
    if not ok:
        raise ValueError(info)


@lru_cache(maxsize=110000)
def profiles(t):
    table = {}
    for a, q, y in t:
        if table.setdefault((a, q), y) != y:
            return None
    if not table:
        return 1
    variants = sorted(set(a for a, q in table))
    queries = sorted(set(q for a, q in table))
    # A missing binary observation can be filled independently with either bit.
    possible = [list(product(*[(table[a,q],) if (a,q) in table else (0,1)
                                for q in queries])) for a in variants]
    return min(len(set(rows)) for rows in product(*possible))


def all_tables(n, p):
    for cells in product((0,1,None), repeat=n*p):
        yield tuple((i//p, i%p, v) for i,v in enumerate(cells) if v is not None)


def ring(n):
    return tuple(r for i in range(n) for r in ((i,i,0), ((i+1)%n,i,1)))


def numbers(t):
    r = profiles(t)
    if r is None:
        return "- XXX - - 000"
    verdict = "".join("Y" if r > k else "E" for k in (1,2,3))
    first = next((str(i) for i in range(1,len(t)+1) if profiles(t[:i]) > 2), "-") if r > 2 else "-"
    subsets = [tuple(x for x in t if x[0] < 4 and x[0] != i) for i in range(4)]
    robust = all(profiles(s) > 2 for s in subsets)
    both = robust and profiles(tuple(x for x in t if x[0] < 2)) > 2
    return f"{r} {verdict} {(r+1)//2} {first} {int(robust)}{int(both)}0"


def grid():
    for key,n,p in [("A",3,3),("B",4,2)]:
        for t in all_tables(n,p):
            yield key,t
    for n in range(2,6):
        t = ring(n)
        yield "C",t
        for i in range(len(t)):
            yield "C",t[:i]+t[i+1:]
    for n in range(2,5):
        t = ring(n)
        yield "D",t*2
        yield "D",t+((0,0,1),)
        yield "D",tuple(reversed(t))
    yield "D",ring(3)[:5]*4 + ring(3)[5:]


def test_cases():
    for key,t in grid():
        yield key + "".join(str(v) for row in t for v in row), numbers(t)


def census():
    hist = {}
    for key,n,p in [("A",3,3),("B",4,2)]:
        rows, first = Counter(), Counter()
        forced, robust = 0,0
        for t in all_tables(n,p):
            v, status, outside, start, blind = numbers(t).split()
            rows[int(v)] += 1
            if status[1] == "Y":
                first[int(start)] += 1
                forced += 1
            check(int(outside) == (int(v)+1)//2, t)
            if blind[0] == "1":
                robust += 1
            check(blind[1:] == "00",t)
        hist[key] = dict(variants=n, queries=p, tables=sum(rows.values()),
                         minimum_states=dict(sorted(rows.items())), forced_k2=forced,
                         first_record_k2=dict(sorted(first.items())),
                         any_three_of_four_k2=robust)
    cycles = {}
    for n in range(2,6):
        t = ring(n)
        r = profiles(t)
        check(r == 2 + n%2, n)
        reduced = [profiles(t[:i]+t[i+1:]) for i in range(len(t))]
        check(set(reduced)=={2},n,reduced)
        cycles[n] = dict(minimum=r, after_each_deletion=reduced)
    check(numbers(ring(3))=="3 YYE 2 6 000")
    check(numbers(ring(3)[:5]*4+ring(3)[5:])=="3 YYE 2 21 000")
    check(numbers(ring(3)+((0,0,1),))=="- XXX - - 000")
    square = tuple((i,q,(i>>(1-q))&1) for i in range(4) for q in range(2))
    check(numbers(square).endswith(" 100"), numbers(square))
    return dict(binary_partial_tables=hist, cycles=cycles, four_symbols=numbers(square),
                comparison_count=sum(1 for _ in grid()))


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
