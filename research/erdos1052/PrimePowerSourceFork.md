# Prime-power divisors of the repeated exponent force separate forks

Assume 257 is the sole repeated odd prime of a unitary-perfect number and write e=v₂₅₇(n)=2ᵏu with u odd and k≥10. Set X=257^(2ᵏ). Each prime power ℓʲ dividing u with ℓ≡2,3,4 (mod 5), and also ℓ=5 with j=1, gives a distinct source fibre with at least two ordinary leaves. There is no restriction on the total available 257 charge. The modular cutoff in [ElevenDyadicFork.lean](ElevenDyadicFork.lean) is kernel-checked. The transfer and simultaneous count below are a paper argument.

For such a prime power put Y=X^(ℓ^(j−1)) and B=(Y^ℓ+1)/(Y+1)=Φ_(2ℓʲ)(X). This is an odd integer greater than one. As X is zero modulo 257, the alternating sum for the quotient gives B≡1 modulo 257. Modulo 11, X has multiplicative order five because 257≡4 has order five and its exponent is a power of two. Both Y+1 and Y^ℓ+1 are units modulo 11. When ℓ≠5, Y has order five, so B≡1 modulo 11 would require ℓ≡1 modulo five. When ℓ=5 and j=1 the numerator is two and the denominator differs from two. Thus B≠1 modulo 11 in all the listed cases.

The odd part of X^u+1 is squarefree by the original unitary balance. It contains B as an entire cyclotomic factor. A composite B therefore has at least two distinct ordinary roots. If B is prime, it is an ordinary root. Since B divides X^u+1 and u is odd, the order of 257 modulo B has 2-adic valuation k+1. In particular 2048 divides B−1. Together with B≡1 modulo 257 this gives B=1+2048·257·h. The residue of B modulo 11 shows 11 does not divide h.

Consider nine successive downward steps from that root. As long as there is a unique ordinary child, it has to be (p+1)/2: each potential parent before the ninth step is 1 modulo four and its shift is 2 modulo 257. Moreover its odd quotient is greater than one, so it has a child. The resulting ten potential vertices, in reverse order, are

    1+2^s·257·h,   2 ≤ s ≤ 11.

They are all 1 modulo four. As 2 generates the nonzero residues modulo 11, one is divisible by 11. It cannot equal 11 and therefore cannot be an ordinary prime. This rules out nine unary steps. At some parent of depth at most eight the shift must have two distinct ordinary prime factors, since every ordinary factor occurs simply. This forces a fork even if charges at more distant vertices are unrestricted.

For simultaneous counting, all the distinct B occur among the factors Φ_(2d)(X) for odd d dividing u. Their product, with the remaining labels included, is X^u+1. Squarefreeness of its odd part makes the B pairwise coprime. A source root already receives its unique supply from X^u+1, and every ordinary vertex has at most one supplier. Ordinary subtrees below different roots are therefore disjoint. The cited labels alone give at least twice the sum of the valuations v_ℓ(u) over primes ℓ≡2,3,4 (mod 5), with two more leaves if 5 divides u. Other labels have their own disjoint roots and can be added separately.
