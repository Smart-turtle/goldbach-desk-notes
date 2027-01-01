"""Check two finite obstructions to proposed constructions, not to PW3b-8.

Independent of Lean, SAT solvers and third-party packages. Coordinates start at 0.
"""
from itertools import combinations, product


def trace(rows, indices):
    return {"".join(row[i] for i in indices) for row in rows}


def vc_at_most_two(rows):
    n = len(next(iter(rows)))
    return all(len(trace(rows, indices)) < 8 for indices in combinations(range(n), 3))


def augmented(rows, center):
    return rows | {center} | {
        center[:i] + str(1-int(b)) + center[i+1:]
        for i, b in enumerate(center)
    }


def require(condition, label):
    if not condition:
        raise ValueError(label)


def four_points():
    old = set("0000 1000 0100 1100 0010 1010 1110 0101 0011".split())
    enlarged = old | {"1111"}
    require(vc_at_most_two(augmented(old, "0000")), "old baseline failed")
    require(vc_at_most_two(enlarged), "VC dimension exceeds 2")
    centers = ["".join(s) for s in product("01", repeat=4)]
    good = [s for s in centers if vc_at_most_two(augmented(enlarged, s))]
    require(not good, "a new baseline exists")
    print(f"4 points: {len(centers)} baselines tested, {len(good)} valid")


def seven_points():
    old = set("1110000 0111100 1001010 0011010 0001101 0011101 1100011 0000111 1000111".split())
    require(vc_at_most_two(augmented(old, "0000000")), "old baseline failed")
    require(vc_at_most_two(old | {"1111111"}), "VC dimension exceeds 2")
    root = "1110000"
    require(root in old and min(x.count("1") for x in old) == root.count("1"),
            "the chosen support is not minimal in size")
    inside = [i for i in range(7) if root[i] == "1"]
    outside = [i for i in range(7) if root[i] == "0"]
    edges = list(product(outside, inside))
    cells = {(i, j): {r for r in old if r[i] == r[j] == "1"} for i, j in edges}
    target = {"001", "010", "100", "011", "101", "110"}
    triples = [s for s in combinations(range(7), 3) if target <= trace(old, s)]
    tried = hits = valid = 0
    for flags in product((False, True), repeat=len(edges)):
        tried += 1
        chosen = [e for e, take in zip(edges, flags) if take]
        if not all(any(i in t and j in t for i, j in chosen) for t in triples):
            continue
        hits += 1
        if all(a[0] != b[0] or cells[a] <= cells[b] or cells[b] <= cells[a]
               for a, b in combinations(chosen, 2)):
            valid += 1
    require(len(triples) == 9 and tried == 4096 and valid == 0, "unexpected count")
    print(f"7 points: {len(triples)} triples, {tried} choices, {hits} covers, {valid} chain covers")
    print("triples:", " ".join("".join(map(str, t)) for t in triples))


if __name__ == "__main__":
    four_points()
    seven_points()
