# Nine divisor indices suffice for the registered valuation-nineteen residual child

The third child of the 1783-branch reduction asks for contradictions at 21 particular divisor indices. The theorem `Official1783Nineteen.third_from_nine` reduces that exact child to an exclusion at each of the following nine indices.

```text
78904  160155  235566  237183  264910  311705  325146  407535  433777
```

The theorem `nine_indices` identifies the list in this order and `count_nine` proves its length and absence of duplicates. In the hypothesis `Clears d`, the ordinary primes satisfy the original integer supply balance, the 1783 support conditions and the two closed-side Euler mass windows at index `d`. The proof applies [the twelve physical exclusions](https://github.com/tctx/left-to-solve-public-proofs/tree/3e8104d68bc2f5f3fcd68afbe410f2e9e7c6835e/research/erdos1052/valuation-19-twelve-shallow) to the other twelve indices. The intermediate theorem `third_from_seventeen` records the earlier four-case exclusion.

This public research certificate by @tctx with AI assistance preserves the original [OMA upstream](https://github.com/lefttosolve2/open-math-agents) sources, their author credits, and the [previously published balance and registry modules](https://github.com/tctx/left-to-solve-public-proofs/tree/316451fb4cd45f2adf66213f530245d768c4bb09/research/erdos1052). Each of the nine exclusions remains a hypothesis of this theorem.

## Replay

Keep the sibling directories `universal-valuation-19`, `valuation-19-index-65739`, `valuation-19-index-518130`, and `valuation-19-twelve-shallow` in the same scout checkout. The runner checks source hashes for all 143 Lean modules and audits the concluding theorem. Use Lean 4.33.1 with formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```
