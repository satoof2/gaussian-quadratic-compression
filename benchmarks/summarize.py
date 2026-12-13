"""Validate the benchmark dimensions and report maxima by compression rule."""

import csv
from pathlib import Path

root = Path(__file__).resolve().parent


def read(name):
    with (root / "output" / name).open() as f:
        return list(csv.DictReader(f))


grid = read("grid.csv")
tails = read("tails.csv")
keys = sorted({(int(r["k"]), int(r["p"])) for r in grid})
assert len(keys) == 13
print("k,p,projection_abs,table2_rel,table3_rel")
for k, p in keys:

    def matches(r, k=k, p=p):
        return int(r["k"]) == k and int(r["p"]) == p

    rows = list(filter(matches, grid))
    assert len(rows) == 6 * 49 and sum(int(r["points"]) for r in rows) == 24062
    values = [max(float(r["absolute"]) for r in rows)]
    for table in ("2", "3"):
        rows = [r for r in tails if matches(r) and r["table"] == table]
        assert len(rows) == 24
        values.append(max(float(r["relative"]) for r in rows))
    print(k, p, *(format(x, ".6g") for x in values), sep=",")
