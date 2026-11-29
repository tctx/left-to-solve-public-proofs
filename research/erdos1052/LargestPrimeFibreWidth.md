# A bound on one fibre would bound the largest prime index

Consider the fixed-257 branch in [the divisor-count argument](Fixed257Divisors.md). Write a=8m and let ℓ be any prime divisor of m. The ordinary primes of the ℓ-fibre form a finite set P rooted at the prime divisors of F=(256^ℓ+1)/257. They include all ordinary descendants under the relation q divides p+1. Let W count those vertices p of P with 4 dividing p+1. Suppose the repeat exponent e is at most E.

There is a computable bound on ℓ in terms of E and W alone. This gives the following equivalent formulation of the remaining prime-size question. It is enough to bound the number of primes congruent to 3 modulo 4 **in the fibre of the largest prime divisor of m**. The other fibres and the repeated-prime component may have arbitrarily many such vertices. The case m=1 is already bounded.

Indeed, set X=2^(8ℓ) and M=∏(1+1/p) on P. Cancellation of the ordinary children gives M=2^S 257^C/F, where S is the sum of dyadic valuations of p+1 and C≤e−1 is its 257 charge. Hence

    (X+1) M = 2^S 257^(C+1).

The global unitary-perfect identity gives 1≤M<2. In particular S<8ℓ, since otherwise the right side is at least 257X and the left side is less than 2(X+1). Put B=2^(8ℓ−S), A=257^(C+1). Then

    B (1+1/X) M = A,       1 ≤ B < A ≤ 257^(E+1).

The fibre is downward closed outside 2 and 257. The ordinary supplier of any ordinary prime is unique if present, and no ordinary prime square divides any shift. At most E vertices have shifts divisible by 257, by the charge bound. Apply the kernel-checked theorem FixedWideBinarySlice.wide_prime_cutoffCore from [GeneralCoreComplete.lean](GeneralCoreComplete.lean) to this single fibre, with its own W, the mark bound E, and denominator bound D=257^(E+1). It yields the explicit conclusion

    2^(8ℓ) ≤ FixedWideBinarySlice.cap (2(W+E)+1) (257^(E+1)).

Conversely a bound on ℓ bounds F and hence all its prime factors. Each ordinary child is strictly smaller than its supplying prime, so every vertex of the fibre is at most F. This bounds W as well. The argument establishes the equivalence and leaves open whether this width is uniformly bounded at fixed E.
