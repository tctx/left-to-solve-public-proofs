# Excluding index 518130 on the 1783 branch

Put `R(d)=257^d / 2^floor(log₂(257^d))`. On the 1783 branch, the two closed sides of an ordinary unitary-perfect supply balance cannot both have Euler masses within `2^−80` of `R(518130)` and `2/R(518130)`. The Lean theorem is `K19ShallowCases.rejected518130`. Its hypotheses, including the nine mandatory primes and closure under ordinary divisibility edges, are specified by `K19ShallowCases.Rejected`.

This is the second physical index exclusion from the 21-case residual search for [the valuation-nineteen assignment](https://github.com/lefttosolve2/open-math-agents/pull/53038). The [first exclusion, index 65739](https://github.com/tctx/left-to-solve-public-proofs/tree/560082b030ecece0cd4aaabb364b6ae3c8ee7e05/research/erdos1052/valuation-19-index-65739), provides the verified 1,240-label inventory and pruning masks. These sources and the [valuation-ten proof](https://github.com/tctx/left-to-solve-public-proofs/tree/16d6b8897706f0f20a800297e40e60f92406ffdd/research/erdos1052/universal-valuation-19) credit the upstream support and balance results.

The new contribution by @tctx with AI assistance includes a kernel-reducible search using a sparse tree of allowed labels, a verified cache of upper bounds, and the generic physical transfer `K19ShallowGeneral.reject_at`. The 382-node decision tree for index 518130 is checked. The same module also verifies the twelve rounded power intervals that will be used to check the other shallow cases. An interval comparison alone does not eliminate an index.

## Replay

Keep the sibling `valuation-19-index-65739` and `universal-valuation-19` directories in the same checkout. With Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```

The manifest records each Lean source hash. The runner checks all dependencies and audits the final theorem.
