# Divisors with an even number of prime factors consume the repeat-257 budget

Use the binary forest and squarefree seed conventions of [the cyclotomic leaf bound](CyclotomicLeafBudget.md). Assume its ordinary Euler product (the product of (p+1)/p over ordinary vertices of the binary forest) is strictly less than 2, as in the fixed crossing-index allocation. Write J=j−1 for its available 257-adic charge and m=a/8. If m has at least two distinct prime factors, its divisor count is bounded by a function of j alone, even when the leaf count is unbounded. This argument uses no search.

For a divisor d>1 of m with an even number of distinct prime factors put k=rad(d), X=256^(d/k), N=φ(k), P=Φ_(2k)(X). The cyclotomic estimate gives
$$
 X^N<P<(1+1/X)X^N .
$$
In an unmarked fibre, multiplication of the shift equations over its full forest gives its Euler product equal to 2^s/P for a nonnegative integer s. Indeed, the odd numerator from every internal edge cancels its child, leaving exactly the distinct seed roots in the denominator; their product is P. There are no odd factors from the core in an unmarked fibre. Since the fibre is nonempty its Euler product exceeds one. Both X^N and 2^s are powers of two; hence 2^s≥2X^N. The resulting Euler factor exceeds 2/(1+1/X)≥512/257>√2. Two such disjoint unmarked fibres would already exceed the entire binary Euler budget. Every even-support divisor d>1 except at most one therefore consumes at least one distinct mark.

In particular let E count all divisors of m with an even number of distinct prime factors, including 1. We have E≤J+2. If the distinct prime factors have multiplicities α₁,…,αᵣ, the two-prime divisors alone give
$$
 \sum_{i<j}\alpha_i\alpha_j\le J+1.
$$
When r≥2, the smallest multiplicity u satisfies u²≤J+1. Remove a prime with multiplicity u from the factorization and let A,B be the counts of even- and odd-support divisors of the remaining factor. Then E=A+uB, while the full odd count is B+uA≤uE. In particular
$$
 \tau(m)\le (1+\lfloor\sqrt{J+1}\rfloor)(J+2).
$$
The one-prime case is outside this last bound: every nontrivial power of a single prime has odd support. This result bounds the divisor count, not the sizes of the prime divisors.
