# State-specific outer supports for the 1783 branch

The three supplied shallow partitions contain 24 pairs of supports. Under the exact-support assumption, prime-factor closure, squarefree unique ownership and the specified tail bound, none of those pairs reaches both required Euler windows. The scope of this numerical experiment is the supplied pairs. An end-to-end physical exclusion also requires a certified partition and a Lean proof connecting its states to the interval calculation.

Run these commands in this directory with Python 3.9 or later. They use the adjacent K19FineNumbers.lean as the source of the target intervals.

```sh
python3 replay_extension.py .. receipt.json
python3 local_extension.py .. 235566 237183 264910 --receipt regenerated.json
```

Replay uses only Python's standard library. Regeneration uses the factor executable when small trial divisors are exhausted. Missing or inconclusive factorization keeps a candidate, so regeneration with a different factor implementation can give a less selective inventory. The stored receipt gives explicit divisors for replay.

The second receipt adds 59 shallow pairs for case 311705 and 12 for 433777. Replay all 71 with `python3 replay_extension.py .. receipt-b.json`. Across both receipts the alternative `trees.json` contains 30 search trees shared among 95 pairs. Their 82 nodes comprise 26 splits on single labels, 51 interval inequalities and five incompatible parent pairs. Run `python3 audit_trees.py` in this directory to check all decisions against the exact integer witnesses and the mapping to each support pair. These are conditional certificates for the listed small supports and allowed outer inventories.
