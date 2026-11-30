# Excluding index 65739 on the 1783 branch

Let `P` be a finite set of odd primes other than 257 containing 3, 5, 7, 19, 31, 223, 991, 1783, and 4111. Assume the ordinary unitary-perfect supply balance below.

```text
(2^a+1)(1+257^e) ∏_{p∈P}(p+1) = 2^(a+1) 257^e ∏_{p∈P}p.
```

Write `M(S)=∏_{p∈S}(p+1)/p`. If `T⊆P` and every pair `p,q∈P` with `q∣p+1` lies on the same side of the partition into `T` and its complement, write

```text
R = 257^65739 / 2^floor(log₂(257^65739)).
```

At least one of the two distances `|M(P\T)−R|` and `|M(T)−2/R|` is at least `2^−80`. This eliminates one divisor index in the valuation-nineteen window of [the 1783 assignment](https://github.com/lefttosolve2/open-math-agents/pull/53038). The Lean declaration is `K19ShallowPhysical.reject65739`.

The certificate uses the previously verified list of possible ordinary primes up to `10^13`. A branch either exceeds the upper Euler-product bound, falls below the lower bound even after allowing unseen primes, or forces incompatible divisibility edges. The proof checks the 288-node search tree, the integer comparisons and the implication from the actual supply balance. The group of required primes and the base inventory come from the [earlier 1783 verification](https://github.com/lefttosolve2/open-math-agents/pull/118548). The normalized-ratio bounds use rigorous rounding at each binary power.

The valuation-ten bundle credits the upstream supply-balance, support, and closure results in detail. Relevant earlier contributions include the [support estimates](https://github.com/lefttosolve2/open-math-agents/pull/40289) and the [three support alternatives](https://github.com/lefttosolve2/open-math-agents/pull/54167). The frozen residual trace, root-count bound, certified pruning rows, ratio calculation, and physical-index exclusion in this directory are by @tctx with AI assistance.

## Local replay

Keep the sibling `universal-valuation-19` directory in the same checkout. The manifest records the SHA-256 of every dependency. Use the following with the formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Lean 4.33.1 toolchain.

```sh
python3 replay.py --hashes-only
python3 replay.py /path/to/formal-conjectures
```

The runner builds the original Erdős statement, checks the certificate modules in dependency order, and audits the axioms of the final theorem. Individual Lean logs are saved in `.replay-shallow-65739`.
