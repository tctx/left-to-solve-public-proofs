# When the first shift forces a composite binary quotient

For prime ℓ dividing m=v₂(n)/8 on the sole-repeated-257 branch, let F=(256^ℓ+1)/257. If ℓ belongs to any of the five classes below, F is composite and hence has at least two distinct ordinary prime factors. Each is greater than 96ℓ. This restricts the prime-quotient branch of the index question without an upper bound on e or on the ordinary forest.

| ℓ modulo d | d | Forbidden factor of F+1 |
|---:|---:|---:|
| 9 | 11 | 23 |
| 49 | 65 | 131 |
| 9 | 17 | 137 |
| 19 | 119 | 239 |
| 1571 | 7735 | 30941 |

In each row, call the last entry q and the first r. Direct modular powering gives 256^d≡1 and 256^r≡−258 mod q. Thus q divides 257(F+1) and, since q≠257 is prime, q divides F+1. If F were prime, it would be ordinary by the binary supply identity. Its ordinary shift would then require q to be ordinary too. But q is 2 modulo 3 and q≠5. The shift of 5 already supplies 3, so ordinary uniqueness forbids q. The squarefreeness of F and the lower bound on its prime factors are supplied by the public binary-root work.

Modulo 12,252,240, the five obstructions exclude 405,216 of 2,211,840 invertible classes. Adding six factors absent from all three previously audited outer inventories (67, 421, 463, 547, 2311, 3433) excludes 576,744 classes in total, or approximately 26.08%. These counts refer to reduced residue classes, not observed solutions or a distribution of candidate indices. The small prime divisors of the modulus lie below the established index floor. PrimeQuotientShiftClasses.py independently generates the divisibility witnesses and computes the union; add --tables for the larger count. A useful limitation of this particular sieve is that the class 1 modulo the common period survives any finite collection of these first-shift obstructions: F is 1 there modulo every odd test prime other than 257.

PrimeQuotientShiftObstructions.lean kernel-verifies exclusion of the five displayed residue classes from ordinary root membership using just the standard axioms in the pinned environment. The classes concern compositeness of F. A composite quotient remains possible under the original problem. See GreedyPrimeQuotientDichotomy.md for its role in the pending reduction. The proof of the ordinary modulus-3 restriction uses the public original supply lemma, where 5 is the unique ordinary supplier of 3.
