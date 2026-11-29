# Repeated-source roots exceed 10¹⁴ on the 607-present branch

Let n be unitary perfect with 257 its only repeated odd prime. Assume 3,5,7,19,31,223,607 divide n and 1783 does not. Write e=v₂₅₇(n). Every odd prime q dividing 257^e+1 exceeds 100,000,000,000,000. The argument below is a paper proof with two exact finite replays. The premise that 607 divides n is explicit.

Every ordinary odd prime (an odd prime of n other than 257) occurs exactly once on the right of the unitary balance. For such a p, all odd prime factors other than 257 of p+1 are ordinary primes, occur in this shift to the first power, and can belong to no other shift. The product of (p+1)/p over all ordinary p is below 2. Prime 5 supplies 3, so every ordinary p other than 5 has p≢2 mod 3. The seven compulsory primes have product of Euler factors 8388608/4196191. Even the six without 607 have product 262144/131347, so an additional ordinary prime p≤476 would raise the product above 2. These facts restrict the finite part of the ordinary forest without restricting the size of its other vertices.

Enumerate an outer set of possible ordinary primes through T=10¹⁴. Each candidate shift has form 2^b257^c times a squarefree product of smaller ordinary children, b≥1. Enumerate the resulting possible primes in increasing order. Reject a candidate if its required descendants together with the mandatory primes would spend an ordinary prime twice or have Euler product at least 2. Exclude 257 and 1783. A child already consumed by one of the seven mandatory shifts cannot be consumed by a new parent. Induction on the smallest missed true prime proves coverage. This enumeration gives 2156 labels; their simultaneous presence is not required.

An odd root q of 257^e+1 belongs to this set if q≤T. It is 1 modulo 3, and 1024 divides e by the Lean proof from the actual unitary-perfect predicate. Thus q is 1 modulo 2048 by the multiplicative order (equivalently the prime-divisor lemma for x^(2^10)+1). In fact the order d_q of 257 modulo q divides 2e and does not divide e. Hence 2048 divides d_q, a stronger test than congruence alone. Exactly eleven labels survive both tests. For each the table gives another prime r outside the certified outer set, with d_r dividing d_q and d_q/d_r odd.

| q | d_q | r |
|---:|---:|---:|
| 2147205121 | 71573504 | 319489 |
| 4311201793 | 4311201792 | 1130497 |
| 68987123713 | 68987123712 | 18433 |
| 82103623681 | 16420724736 | 319489 |
| 4398689820673 | 244371656704 | 114689 |
| 10098520104961 | 3366173368320 | 286721 |
| 17175703222273 | 17175703222272 | 817153 |
| 34351512778753 | 2642424059904 | 1130497 |
| 35455458263041 | 35455458263040 | 9732097 |
| 40393929879553 | 20196964939776 | 1130497 |
| 70910916526081 | 17727729131520 | 147457 |

Since e is an odd multiple of d_q/2, it is also an odd multiple of d_r/2. The power 257^e is therefore −1 modulo r. This would force the omitted prime r to divide n. This final step uses the actual repeated source and eliminates every one of the eleven combinatorially admissible roots. The order-transfer implication itself also passes the Lean kernel in OrderRootTransfer.lean.

Run `python3 AnchoredRepeatedRootOrders.py 100000000000000 --labels anchored-root-labels-1e14.txt` and `python3 AuditAnchoredRootOrders.py` in the same directory. The second replay rebuilds child factorizations independently, enumerates products from the completed outer set rather than growing the first heap, and checks the smallest-omission argument. It considers 42,049 unlisted shifts after its compatibility filters. Both procedures use exact prime tests, integer products or rational comparisons. All eleven order transfers are rechecked, including exact order minimality by modular exponentiation for each prime divisor of the order.

The result concerns the odd prime divisors of the repeated source 257^e+1. The ordinary shift forest can contain much smaller primes, including the mandatory primes in the premise.
