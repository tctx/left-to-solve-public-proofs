# Prime index 47 modulo 48 forces a first-shift branch or a 257 charge

Let ℓ be a prime divisor of v₂(n)/8 on the sole-repeated-257 branch, and let F=(256^ℓ+1)/257. If ℓ≡47 mod 48 and F is prime, either 257 divides F+1 or the first shift F+1 already has two distinct ordinary prime factors.

An Atlas Codex subscription worker suggested the obstruction from 769 and its forbidden child 11. The exact period of 256 modulo 769 is 48, so 256^ℓ≡766 and F≡766≡−3 mod 769. Also F≡1 mod 4. If its shift were uncharged with no pair of ordinary children, its odd part x=(F+1)/2>1 would be its unique ordinary child. But 769 divides x+1, forcing 769 to be ordinary. Its shift 770 then makes 11 ordinary, impossible since 5 already supplies 3 and 11≡2 mod 3. PrimeIndexFortyEight.lean proves the mark-or-fork conclusion from the actual balance and forest. The 769 calculation only requires that 48 is a period.

This statement concerns the source's very first shift. The adjoining theorem PrimeIndexLargeFork.lean proves an arbitrarily large lower bound on the two branch factors at one of the first eight shifts on a different explicit progression.
