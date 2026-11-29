# Charging all odd-support divisors of the binary index

On the sole-repeated-257 branch, let m=v₂(n)/8, e=v₂₅₇(n). Let d>1 divide m and let C_d be its actual cyclotomic-fibre charge. For every d with an odd number of distinct prime divisors,

    C_d ≥ 65536 if d is squarefree, and C_d ≥ 65537 otherwise.

The joint interval certificate covers charges up to 65536 by two exact implementations, with the exceptional normalized exponent 52670 independently eliminated by AuditDeepJointCharge.py. This application uses the local canonical fibre identity and its disjointness from all the other labels. It does not impose a bound on the number of roots or leaves.

To verify the transfer, write μ for the Möbius function and X=256. The fibre integer is Φ_(2d)(X)=∏_{k|d}(X^k+1)^μ(d/k) for odd d. Dividing by X^φ(d) gives the product of (1+X^(-k))^μ(d/k). The k=1 term is (257/256)^μ(d). Every other term has k≥241 by the known prime-index exclusions. For the remaining product V,

    |log V| ≤ ∑_{k≥241} X^(-k) = X^(-241)/(1−1/X) < 2·2^(-1928).

Consequently both V and 1/V differ from 1 by less than 4·2^(-1928). The actual local Euler product is a power of 2 times 257^j/V, where j=C_d−μ(d). For a squarefree odd-support d, j=C_d+1≥1. For nonsquarefree odd-support d, j=C_d≥1 by the locally Lean-checked negative radical sign lemma odd_pays. For 1≤j≤65536 the normalized R=257^j/2^floor(log₂(257^j)) is strictly farther than 2^(-80) from both dyadic endpoints 1 and 2. Thus the actual fibre lies within 2^(-80) of R and its complement within 2^(-80) of 2/R, by the full unitary balance. This contradicts the joint interval exclusion. The following standalone loop checks both endpoint inequalities by integer arithmetic.

    z = 1
    for j in range(1, 65537):
        z *= 257
        scale = 1 << (z.bit_length() - 1)
        assert min(z-scale, 2*scale-z) * 2**80 > scale

The same argument excludes a zero charge for squarefree even-support d>1, by assigning the R window to the complement when j=−1 (the normalized reciprocal of 257 is 2/R(1)). More generally every d>1 either has C_d=μ(d)≥0, or has j≥65537; j=−1 is the only possible negative index. The odd-support lower bounds above include the separate positive-charge theorem in the μ(d)=0 case.

## A bound on the factorization of m

Let m=∏p_i^k_i with r≥1 distinct primes. Put W=∑_{|I| odd}∏_{i∈I}k_i. This counts the divisors with odd support; 2^(r−1) of them are squarefree. Actual charges of distinct divisors sum to at most e−1, so

    65537 W − 2^(r−1) ≤ e−1.

In particular 65536·2^(r−1) ≤ e−1 and 65536·Ω(m) ≤ e−1. At the first possible exponent e=524288 the bound is W≤7, r≤3. For r=3 this means k₁+k₂+k₃+k₁k₂k₃≤7, giving only (1,1,1) and permutations of (2,1,1). For r=2 one has k₁+k₂≤7, hence at most 20 divisors, achieved by the relaxed bound at (3,4). For r=1 there are at most 8 divisors. Therefore, conditionally on e=524288, m has **at most 20 positive divisors**. This leaves the sizes of the prime indices open.

Sources: AllLeafJointExclusion.md, AuditAllLeafJointCharges.py, AuditDeepJointCharge.py, and the charge and positivity theorems in the divisor-count submission https://github.com/lefttosolve2/open-math-agents/pull/72340 .
