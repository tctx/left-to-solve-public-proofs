# The 21-index child of the valuation-19 reduction

The theorem `Official1783Nineteen.third_verified` in `../K19ThirdCombined.lean` proves H3 of the 1783 reduction in upstream PR 124329. On this branch, the unitary-perfect balance equation forces a finite prime support and two closed Euler-product windows. The proof excludes every one of the 21 indices listed in H3. The other children of the reduction and the root finiteness conjecture are separate targets.

Sixteen indices have individual or grouped physical exclusions in the predecessor certificate. For the final five, Lean checks a total of 6,053 shallow search nodes. Their surviving branches lead to 76 local support inventories extending the cutoff from 10¹³ to 10¹⁶. The terminal proofs use upper and lower Euler-product bounds, uniqueness of a supplier, or the absence of a required child. The final theorem has no additional mathematical hypotheses beyond H3 and its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

Use a full checkout of the public scout branch. Keep the sibling certificate directories and the Lean files directly above this directory. The manifest includes the pending reduction source needed to name the child and preserves the upstream credits. Use Lean 4.33.1 with formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Mathlib dependencies.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```

The first command checks every source digest. The second compiles the modules in order and checks the final axiom audit. The included kernel log records the verification in the research workspace. Framework credit requires an accepted submission and a merge.
