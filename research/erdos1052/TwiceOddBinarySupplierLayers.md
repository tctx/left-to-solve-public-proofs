# Prime-power witnesses for a twice-odd binary exponent

Let n be unitary perfect and v₂(n)=2u with u odd. Let E be the number of odd prime factors p of n with p≡2 modulo 3 and v_p(n) even. Then, without a squarefreeness assumption on 4^u+1,

    1 + v₅(u) + 2 Σ_{ℓ prime, ℓ≠5, ℓ≡5 or 7 mod8} v_ℓ(u) ≤ v₃(n)+E.

In particular the possible exponents 2u have density zero relative to integers congruent to 2 modulo 4 if v₃(n)+E is bounded. If v₃(n)=1 and E=0, every prime factor of u is 1 or 3 modulo 8.

For odd t put α=1+i, D_t=N(1−α^t), E_t=N(1+α^t), with N the Gaussian norm. Both are positive odd integers. Their product is N(1−α^(2t))=4^t+1 since α²=2i and i^t is imaginary. Explicitly D_t=2^t+1−ε(t)2^((t+1)/2), E_t=2^t+1+ε(t)2^((t+1)/2), where ε(t) is + for t≡1,7 modulo 8 and − for t≡3,5. The difference is a signed power of 2, so gcd(D_t,E_t)=1. For odd ℓ the Gaussian divisibilities 1−x | 1−x^ℓ and 1+x | 1+x^ℓ show D_t|D_(tℓ), E_t|E_(tℓ).

Reduction modulo 3 gives D_t≡1 for t≡1,3 modulo 8 and D_t≡−1 for t≡5,7. Hence D_t modulo 3 is the quadratic character (−2/t), multiplicative in odd t. As D_t E_t≡−1, E_t≡−D_t modulo 3. Moreover 5∤D_t for every odd t: evaluating the explicit formula in the four classes modulo 8 gives D_t≡1,3,1,3 modulo 5 for t≡1,3,5,7 respectively.

For every ℓ in either tested class and every j≥1 with ℓ^j|u, take t=ℓ^(j−1). Both U=D_(tℓ)/D_t and V=E_(tℓ)/E_t reduce to −1 modulo 3. Each has a prime witness p≡2 modulo 3; U and V are coprime so the two are distinct. Their product is (4^(tℓ)+1)/(4^t+1), congruent to ℓ modulo 4^t+1 by the alternating quotient identity. Thus a witness with p|4^t+1 has p=ℓ, and Frobenius reduces 4^(ℓ^(j−1))+1 to 5 modulo ℓ. The only such exception is ℓ=p=5. For ℓ≠5 both witnesses, and for ℓ=5 the witness in U, have p∤4^t+1. Their order for −4 modulo p is therefore exactly ℓ^j, and their order for 2 is exactly 4ℓ^j. Indeed 2^(2ℓ^j)=−1 and a smaller candidate order with the same 2-part divides 4ℓ^(j−1), which would force 4^t=−1 mod p since t is odd. Different labels have distinct witnesses. None of these witnesses is 5, and 5 itself always divides 4^u+1. All the counted primes are odd primes in the binary unitary component of n. The supplier theorem applied with target 3 gives the displayed budget, with each even-exponent witness charged only to E.

The prime label classes 5 and 7 modulo 8 have combined reciprocal-prime sum (1/2)log log X+O(1). The finite CRT block proof and mean-variance argument in FixedBaseExponentSuppliers.md apply here. The doubled multiplicity gives, outside O(X/(log log X)^(1/3)) odd u≤X, the lower bound v₃(n)+E ≥ log log X−O((log log X)^(2/3)) whenever 2u occurs as binary exponent.

Earlier branch results include @Progren's first-layer Aurifeuillean obstruction, FixedCoreTwice.two_witnesses and seed_residue_lower_bound in R2.H2.R5 (two witnesses per prime ≠5), and @RubberDuckDebug316's chain_lower in R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2 (multiplicity under a squarefree seed). The independent prime-power quotient and exact orders used here cover nonsquarefree seeds and retain the prime 5's own higher layers. This is a paper proof.
