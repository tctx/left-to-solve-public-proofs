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

## Localizing the compulsory wide primes

For each E and Y≥2 there is a computable t=t(E,Y) such that 8ℓ≥t forces a wide vertex of this same fibre in (Y,2^t]. In particular the wide vertices demanded by a moving prime index cannot all escape to infinity at once.

Here are explicit choices. Let U₀=2 and iterate 2(E+Y) times:
Hᵢ=max(3,Y,2·257^E·Uᵢ!), Uᵢ₊₁=1+Hᵢ·2^Hᵢ. Put F₀ equal to the last Uᵢ. Choose t≥1 with 2^t≥Y and 2^t>257^(E+1)·F₀!·(2E+2t+5).

If the interval had no wide vertex, truncate the fibre to p≤2^t. The proof in [EffectiveWidePrimeIntervals.md](EffectiveWidePrimeIntervals.md) applies inside this downward-closed truncation. It has at most E marked vertices, Y wide vertices, and E+Y leaves, hence at most 2(E+Y) vertices that are wide, marked, or branching. In a narrow exceptional shift the 257-part is at most 257^E and the ordinary child product divides the factorial of the previous cutoff. On each intervening string Fermat's theorem forces a stop. Thus every truncated vertex is at most F₀.

Its truncated Euler product H has denominator dividing F₀!. The exact identity yields BH<A, so 1−BH/A≥1/(A·F₀!). The logarithmic gap log(A/(BH)) is at least that large. On the other hand, it is the sum of log(1+1/X) and the log Euler factors for p>2^t in this fibre. The shell estimate applies within the fibre with at most E marks, giving the upper bound (2E+2t+5)/2^t. This contradicts the choice of t. The argument is a paper consequence of the shell and localization estimates.
