"""A small independent reader for the five-interval lower-bound certificate.

Python 3.9+, standard library only. The program checks all sign alternatives
and all positive linear combinations using ordinary unbounded integers.
Lean additionally proves the geometric derivation and the checker itself.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import re

SRC = Path(__file__).resolve().parent.parent / "Folding" / "Five"
ZERO = (0,) * 10


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def add(*rows):
    return tuple(map(sum, zip(*rows))) if rows else ZERO


def times(n, row):
    return tuple(n * a for a in row)


def minus(a, b):
    return add(a, times(-1, b))


def lower(r):
    # All widths are nonnegative and sum to 14.
    # All gaps are nonnegative and sum to at most 14.
    return 14 * min(r[:5]) + 14 * min(0, *r[5:9]) + r[9]


basis = [tuple(int(i == j) for j in range(10)) for i in range(10)]
W, G, E = basis[:5], basis[5:9], basis[9]
L = [add(*W[:i], *G[:i]) for i in range(5)]
R = [add(L[i], W[i]) for i in range(5)]
target = times(6, E)


def initial(o):
    singles = [minus(a, target) for a in W]
    short = [minus(a, times(3, E)) for i, a in enumerate(W) if i != o]
    spans = [minus(minus(add(*W[i:j+1]), add(*G[i:j])), target)
             for i, j in combinations(range(5), 2)]
    return singles + short + spans


def get_specs():
    data = (SRC / "Specs.lean").read_text(encoding="utf-8-sig")
    data = data.split("def specs : List Spec := [", 1)[1].split("theorem specs_ok", 1)[0]
    found = re.findall(r"⟨\[((?:\(\d+,\d+\),?)+)\],\s*\[([^\]]+)\]⟩", data)
    checked, tests = [], 0
    for p, r in found:
        pairs = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+)\)", p)]
        require(all(0 <= i < 5 and 0 <= j < 5 for i, j in pairs), "bad pair")
        require(len(set(pairs)) == len(pairs), "duplicate pair")
        require(set(pairs) == {(j, i) for i, j in pairs}, "asymmetric selection")
        rows = [tuple(map(int, w.split(","))) for w in re.findall(r"⟨([^⟩]+)⟩", r)]
        require(bool(rows) and all(len(w) == 10 for w in rows), "bad linear row")
        coords = [add(L[i], R[j]) for i, j in pairs]
        total = minus(add(*(W[i] for i, j in pairs)), target)
        n = len(coords)
        for bottom in combinations(range(n), n // 2):
            rest = set(range(n)) - set(bottom)
            for middle in rest if n % 2 else [None]:
                # W - (sum of upper half - sum of lower half) - 6.
                score = total
                for k, x in enumerate(coords):
                    if k != middle:
                        score = add(score, x) if k in bottom else minus(score, x)
                # A retained row is at most this score on the whole domain.
                require(any(lower(minus(score, row)) >= 0 for row in rows),
                        "a median sign assignment was dropped")
                tests += 1
        checked.append(rows)
    require(len(checked) == 52, "incorrect number of clauses")
    print(f"Verified {len(checked)} clauses, {sum(map(len,checked))} retained rows, "
          f"{tests} signed sums.")
    return checked


def tree_tokens(o):
    text = (SRC / f"Tree{o}.lean").read_text(encoding="utf-8-sig")
    data = text.split(f"def tree{o} : Tree :=", 1)[1].split("theorem", 1)[0]
    pattern = r"\.fork|\.tip|0x[0-9a-fA-F]+|\d+|[\[\],]"
    require(not re.sub(pattern, "", data).strip(), "unparsed input")
    return iter(re.findall(pattern, data))


def check_case(o, specs):
    tokens = tree_tokens(o)
    counts = Counter()

    def check(path, depth):
        counts["depth"] = max(counts["depth"], depth)
        kind = next(tokens)
        if kind == ".tip":
            counts["tips"] += 1
            z = int(next(tokens), 0)
            total, terms = ZERO, 0
            while z:
                digit, z = z % 2**40, z // 2**40
                idx, factor = digit % 256 - 1, digit // 256 + 1
                require(0 <= idx < len(path), "index outside the path")
                total = add(total, times(factor, path[idx]))
                terms += 1
            require(1 <= terms <= 11 and lower(total) >= 0, "invalid contradiction")
            return
        require(kind == ".fork", "invalid node")
        counts["forks"] += 1
        rows = specs[int(next(tokens))]
        require(next(tokens) == "[", "expected opening bracket")
        for k, row in enumerate(rows):
            if k:
                require(next(tokens) == ",", "missing case")
            check([row] + path, depth + 1)
        require(next(tokens) == "]", "wrong number of branches")

    check(initial(o), 0)
    require(next(tokens, None) is None, "trailing cases")
    print(f"o={o}  forks={counts['forks']:3d}  leaves={counts['tips']:4d}  "
          f"depth={counts['depth']}")
    return counts["tips"]


def main():
    cells = [0, 1, 2, 8, 9, 10, 16, 20, 21, 22, 23, 25, 26, 27]
    c = Counter(i + j + 1 for i in cells for j in cells)
    require(len(cells) == 14 and max(c.values()) == c[11] == 6, "bad upper bound")
    print("Upper witness, C[1..55] =", " ".join(str(c[k]) for k in range(1, 56)))
    specs = get_specs()
    total = sum(check_case(o, specs) for o in range(5))
    print(f"PASS. Checked {total} contradictions. Sharp five-interval ratio 6/28 = 3/14.")


if __name__ == "__main__":
    main()
