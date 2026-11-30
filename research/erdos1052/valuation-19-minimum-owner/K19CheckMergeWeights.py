"""Validate a sparse root-weight packet and each stated low-end inequality.
Usage: python3 K19CheckMergeWeights.py K19MergeWeight78904.json ...
The cut, propagation, and the stated smooth cap are external hypotheses."""
from fractions import Fraction
from math import prod
from pathlib import Path
import json
import sys


def verify(packet):
    cutoff = packet["T"]
    rows = {}
    for q, lower, evidence in packet["rows"]:
        assert q > 2 and q % 2 and q not in rows
        assert cutoff + 1 < lower <= 2*q*q - 1
        observed = {(k, j): d for k, j, d in evidence}
        assert len(observed) == len(evidence)
        shift = q
        j = 0
        while 2*shift - 1 < lower:
            k = 1
            while (p := (shift << k) - 1) < lower:
                if p > cutoff:
                    d = observed.pop((k, j))
                    assert 1 < d < p and p % d == 0
                k += 1
            shift *= 257
            j += 1
        assert not observed
        rows[q] = lower
    cap = Fraction(*packet["smooth_cap"])
    for state in packet["terminals"]:
        candidates = state["possible"]
        forced = state["forced"]
        assert len(candidates) == len(set(candidates))
        assert set(forced) <= set(candidates)
        upper = cap * prod(Fraction(p+1,p) for p in candidates)
        for q in candidates:
            if all((r+1) % q for r in forced):
                lower = rows.get(q, cutoff+1)
                upper *= Fraction(lower+1, lower-1)
        assert upper <= Fraction(state["lo"], 2**96)
    return len(rows), len(packet["terminals"])


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        weights, terminals = verify(json.loads(Path(filename).read_text()))
        print(f"{filename}: {weights} weights and {terminals} low-end inequalities verified")
