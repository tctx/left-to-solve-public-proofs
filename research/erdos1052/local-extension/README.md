# State-specific outer supports for the 1783 branch

The three supplied shallow partitions contain 24 pairs of supports. Under the exact-support assumption, prime-factor closure, squarefree unique ownership and the specified tail bound, none of those pairs reaches both required Euler windows. The scope of this numerical experiment is the supplied pairs. An end-to-end physical exclusion also requires a certified partition and a Lean proof connecting its states to the interval calculation.

Run these commands in this directory with Python 3.9 or later. They use the adjacent K19FineNumbers.lean as the source of the target intervals.

```sh
python3 replay_extension.py .. receipt.json
python3 local_extension.py .. 235566 237183 264910 --receipt regenerated.json
```

Replay uses only Python's standard library. Regeneration uses the factor executable when small trial divisors are exhausted. Missing or inconclusive factorization keeps a candidate, so regeneration with a different factor implementation can give a less selective inventory. The stored receipt gives explicit divisors for replay.
