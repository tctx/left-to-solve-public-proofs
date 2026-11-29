# A uniform sublinear bound on the divisor count of the odd binary exponent

Write a=8m, j=J+1, and assume the binary divisor-fibre decomposition with at most one unmarked nontrivial fibre. The latter follows from the odd-ω mark theorem and the even-ω large-mass bound; in the 223-present leaf every nontrivial fibre is marked. Then

    τ(m) = O(j/log(j+2)).

The constants are absolute. This bounds the arithmetic shape of m and does not bound a prime divisor of m.

Fix an integer K≥1 and let H=2K+2. Suppose first that a prime r satisfies r^α||m and, with h minimal such that r^h≥H, either r≥H or α≥2h. Necessarily h≤α. Put n=m/r^α. For each e|n, bundle the fibres e,er,…,er^h and keep each er^i, h<i≤α, as a singleton. Drop the bottom bundle at e=1 because its initial member is the distinguished seed 257. There are exactly

    G = τ(n)(α−h+1)−1 ≥ τ(m)/2−1

remaining disjoint groups. For r≥H take h=1; otherwise α≥2h gives the displayed fraction.

For a bottom bundle, r∤2e implies the exact identity

    ∏_(i=0)^h Φ_(2er^i)(256) = Φ_(2e)(256^(r^h)).

The seed-root product of a singleton has the same form Φ_(2k)(Y) with Y=256^((e/rad(e))r^(i−1))≥256^H, k=rad(er^i). For a bundle take k=e and Y=256^(r^h). In either case the normalized ratio γ=Φ_(2k)(Y)/Y^φ(k) satisfies |γ−1|≤2/Y, uniformly for every k. This follows from the Möbius product and the bounds 1−A≤γ≤1/(1−A), A=Σ_(w≥1)Y^(−w)=1/(Y−1).

Let C be the total 257 charge in the group, and M its Euler product. Cancelling simple supplies across the union gives M=u/γ, u=257^C/2^t for an integer t. We have 1<M<2. At most one group can have C=0. If 1≤C≤K, then 1/2<u<4, t≥0, and 2^t<2·257^K. Since u≠1, |u−1|≥1/(2·257^K). The normalized error 2/256^H is smaller than 1/(4·257^K). Therefore u>1 and M≥1+1/(8·257^K). The product of the Euler masses of all groups is below 2, so there are fewer than 8·257^K such groups. Every other group spends at least K+1 copies of 257. Hence in this case

    τ(m) ≤ 2[J/(K+1) + 8·257^K + 2].

If there is no qualifying r, every prime divisor r is less than H and α<2ceil(log_r H). For r>√H this gives α+1≤4. For r≤√H use α+1≤2+2log₅ H since 2,3∤m. There are at most H and √H primes in these two ranges, respectively, so

    τ(m) ≤ 4^H (2+2log₅ H)^√H = exp(O(K)).

Choose K=max(1,floor(c log(j+2))) with a fixed sufficiently small positive c. The two exponential bounds in K are O(√j) for large j. The result follows.

## Optional power saving with two logarithms

A fixed-base lower bound for a nonzero linear form C log 257−t log 2 gives |257^C/2^t−1|≥c₀ K^(−κ) for effective c₀,κ>0 when 1≤C≤K and u is near 1; then t=O(K). Multiplicative independence follows from unique factorization. Choose H an adequately large fixed multiple of log(K+2), giving normalized cyclotomic error below c₀ K^(−κ)/2. The same counting gives O(K^κ+J/K) in the good-prime case and exp(O(H))=O(K^A) in the remaining case, with effective A. Optimizing K as a small fixed positive power of j proves τ(m)=O(j^(1−ε)) for an effective ε>0. No numerical value of ε is asserted here. The elementary result above does not use transcendence theory. [Matveev, An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers II](https://www.mathnet.ru/eng/im314).

## Repeated exponent

The same proof applies to e=2^k u on the repeated side, with 2-adic budget h−1. Use the source base 257^(2^k). For odd d|u greater than 1, Φ_(2d)(257^(2^k)) is odd, and every fibre has an ordinary root. Its total dyadic cost S is positive even when no 257 charge occurs. In each bundle the normalized mass is now (2^S/257^t)/γ for an integer t. When 1≤S≤K and the unnormalized ratio lies near 1, its positive denominator is below 2^(K+1), hence it is separated from 1 by at least 2^(−K−1). The same grouping partition, dropping the initial even fibre, gives τ(u)=O(h/log(h+2)). Here u may include 3, so replace log₅H by log₃H in the elementary exceptional case; this does not affect the conclusion. The two-log refinement applies with the same fixed bases.
