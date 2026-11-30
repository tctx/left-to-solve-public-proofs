# Twelve divisor indices on the valuation-nineteen 1783 branch

Write $R(d)=257^d/2^{\lfloor\log_2(257^d)\rfloor}$. Consider an ordinary unitary-perfect supply balance with repeated prime 257 and with 3, 5, 7, 19, 31, 223, 991, 1783 and 4111 in its ordinary support. Split that support into two sides so that a prime and each ordinary prime divisor of its successor belong to the same side. For each of the following indices, the Euler masses on the sides cannot simultaneously be within $2^{-80}$ of $R(d)$ and $2/R(d)$.

```text
65739  67036  69686  97999  209759  215528
270244  300477  312069  313803  488928  518130
```

The precise hypotheses are in `K19ShallowCases.Rejected`. The conjunction over this list is `K19ShallowCases.shallow_complete`. It discharges the twelve cases that use a prime inventory through $10^{13}$ in the 21-index residual search for [#53038.H2](https://github.com/lefttosolve2/open-math-agents/pull/53038).

The numerical argument bounds each side's Euler product using rational coefficients. In the few decision-tree leaves where that bound cannot decide the inequality, an exact bound on free parents does. Lean checks bounded subtrees separately and equates their inputs to the actual child states. A final theorem transfers each numerical inequality to the original integer balance.

These certificates are by @tctx with AI assistance. The checked balance, prime inventory and support lemmas retain their public source attributions. The [existing coefficient, mask and interval modules](https://github.com/tctx/left-to-solve-public-proofs/tree/316451fb4cd45f2adf66213f530245d768c4bb09/research/erdos1052) are frozen here at the versions used in the replay.

## Replay

Keep the sibling directories `universal-valuation-19`, `valuation-19-index-65739` and `valuation-19-index-518130` in the same checkout. The runner validates the SHA-256 of each source, compiles the modules in dependency order and checks the axiom report of the final theorem. The toolchain is Lean 4.33.1. The formal-conjectures commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```
