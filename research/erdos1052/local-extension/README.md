# State-specific outer supports for the 1783 branch

The three supplied shallow partitions contain 24 pairs of supports. Under the exact-support assumption, prime-factor closure, squarefree unique ownership and the specified tail bound, none of those pairs reaches both required Euler windows. The scope of this numerical experiment is the supplied pairs. An end-to-end physical exclusion also requires a certified partition and a Lean proof connecting its states to the interval calculation.

Run these commands in this directory with Python 3.9 or later. They use the adjacent K19FineNumbers.lean as the source of the target intervals.

```sh
python3 replay_extension.py .. receipt.json
python3 local_extension.py .. 235566 237183 264910 --receipt regenerated.json
```

Replay uses only Python's standard library. Regeneration uses the factor executable when small trial divisors are exhausted. Missing or inconclusive factorization keeps a candidate, so regeneration with a different factor implementation can give a less selective inventory. The stored receipt gives explicit divisors for replay.

The second receipt adds 59 shallow pairs for case 311705 and 12 for 433777. Replay all 71 with `python3 replay_extension.py .. receipt-b.json`. Across both receipts the alternative `trees.json` contains 30 search trees shared among 95 pairs. Their 82 nodes comprise 26 splits on single labels, 51 interval inequalities and five incompatible parent pairs. Run `python3 audit_trees.py` in this directory to check all decisions against the exact integer witnesses and the mapping to each support pair. These are conditional certificates for the listed small supports and allowed outer inventories.

## Complete numerical replay with the unweighted tail bound

Run `python3 replay_two_cutoffs.py two-cutoffs.json` here. This certificate follows the shallow partitions for cases 235566, 237183, 264910, 311705 and 433777 from their initial states. It uses 10¹³ for the first cutoff and 10¹⁶ for the second. At a deeper terminal it permits up to four undecided small labels per side. It records divisors that rule out composite candidates, verifies the finite local inventories under each required/possible support, and checks every interval bound with exact rational arithmetic. A Lucas–Pratt certificate supplies the primality of 4538298659766271, needed once when a chosen parent forces that missing child.

The initial roster is the 1,240-label 1783 census through 10¹³. The checker reconstructs the internal ordinary children from divisibility and checks the supplied reachability and clash masks against that graph. The mathematical prerequisites include completeness of the initial roster, the mandatory groups shown in the checker, closure and unique parenthood on both sides, the supplied target windows, and the smooth-tail bounds at both cutoffs. The first bound is in K19SharpShallowCap.lean and the second in K19SmoothCap.lean. The JSON and Python package supply a research certificate. A framework submission requires Lean verification of the complete implication.
