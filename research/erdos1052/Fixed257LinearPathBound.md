# A linear height bound except at a 1 mod 257 side prime

Let ℓ be a prime index of a fixed-257 binary fibre. Use the factor inventory and path of RecurringSmallPrimePath.md. Write S for all the ordinary side labels of that path, including discarded top roots, and c for the sum of its 257 charges. Put L = 257^(1+c) · ∏_{r∈S} r. If every r∈S satisfies r≢1 mod 257, then

    8ℓ ≤ 28L.

This also holds for any descending path with the same side restriction. In particular a one-leaf fibre satisfies 8ℓ ≤ 28·257^e since the seed has already spent one of the e copies of 257. In the two-leaf case there is precisely one side label r. Either r≡1 mod 257, or r≥8ℓ/(28·257^e). This is a necessary restriction on actual fibres; bounding all indices at bounded e remains open.

## A recurring divisor with period at most 16M

Every path denominator has form M=257^t B, t≥1, where B is the product of the ordinary side labels already encountered, including those discarded at the top. The labels are distinct and odd. Under the stated hypothesis, 257 does not divide φ(B)=∏_{r|B}(r−1), including B=1. Put s=16·257^(t−1)·φ(B). Euler's theorem modulo B gives B | 2^s−1. Since 2^16−1=255·257, odd-prime LTE gives v₂₅₇(2^s−1)=1+v₂₅₇(s/16)=t. Thus A=(2^s−1)/M is an integer prime to 257. For k≥0, binomial expansion gives

    2^(ks) = (1+MA)^k ≡ 1+kMA (mod 257M).

Here 257 | M. The remainder modulo M is 1, so floor(2^(ks)/M)+1 ≡ kA+1 (mod 257). There is a unique k modulo 257 for which this vanishes. Hence some height in every 257s consecutive heights has ceiling divisible by 257, and 257s=16·257^t·φ(B)≤16M.

## Summing the segments

On a high constant-denominator segment every intermediate ceiling is a power of two times an ordinary prime, as in LargestChildPathBound.lean. It cannot be divisible by 257. Thus its interior height span is <16M. Departing from its bottom high vertex costs at most M more heights by the carry identity. The denominators of successive high blocks increase by a factor at least 3, so their sum is at most 3L/2. The final low height is at most 2L. The initial height 8ℓ is therefore at most (2+17·3/2)L = 55L/2 ≤28L. The same estimate applies if the very first height is low. The argument is a written proof; the existing kernel-checked general path theorem uses the quadratic period.

The hypothesis can be weakened at each denominator to v₂₅₇(ord_B(2))≤t−1: choose s=lcm(ord_B(2),16·257^(t−1)) (use order 1 for B=1). Its 257-adic valuation is t−1 and it divides 16·257^(t−1)·φ(B). The same proof applies. Consequently any failure of the linear bound requires an actual side prime r at a visited denominator 257^tB with ord_r(2) divisible by 257^t, and hence r≡1 mod 257^t.
