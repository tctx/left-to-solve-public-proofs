# Exactly one of 3967 and 4111 occurs on the 607-present arm

Assume the repeat-257 branch with ordinary primes 3,5,7,19,31,223,607 present; 13,37,61,127,151,1783 absent; a≥24 and e≥32. Here 607 is an explicit hypothesis of this proof. A separate no-607 argument would be needed to turn this into an unconditional consequence for the entire 223-present, 1783-absent assignment. This proof works whether e is merely ≥32 or is required to be divisible by 1024.

Let M denote the product of (p+1)/p over the entire set of ordinary primes, excluding 2 and 257. The original unitary-perfect identity gives

    M = 2/((1+2^(−a))(1+257^(−e))) ≥ (2^25/(2^24+1))·(257^32/(257^32+1)) > 1999999/1000000.

The ordinary factorization of every shift p+1 contains powers of 2 and 257 and pairwise distinct ordinary children. Ordinary child sets of different parents are disjoint, by exponent-one balance. Each child gets at most one parent and is strictly smaller than that parent. The mandatory seven give K=8388608/4196191. Including both 3967 and 4111 would make M≥4415226380288/2207512804657>2. It remains to exclude the case where neither occurs.

## The finite prefix

Set T=1048576. Process every odd prime p≤T apart from 257 and the forbidden labels. Each ordinary child of p is strictly smaller than p. Discard p if its shift contains a repeated ordinary factor or a child that cannot occur. Enforce compatibility of its full downward closure with the mandatory seven. Repetition of a child between distinct parents and an Euler product ≥2 both certify an impossible closure. The resulting outer set of 26 candidates is

    3, 5, 7, 19, 31, 223, 607, 8191, 16381, 16447, 19423, 37633, 63487,
    131071, 155383, 253951, 262111, 263167, 507901, 524221, 524287,
    528391, 602143, 1019713, 1048447, 1048573.

The 4464 compatible choices of these labels contain the seven required labels, are closed under all ordinary children, have pairwise disjoint child sets, and have exact product m₀<2. For a selected prefix let U be its exposed tops, namely the selected vertices unused by any other selected shift.

## The infinite tail

If p is a child of q then q+1 is divisible by 2p, giving q−1≥2(p−1). Consequently the entire upward path starting at p contributes at most B(p)=(p+1)/(p−1): the ith vertex is at least 2^i(p−1)+1, and multiplying the corresponding Euler bounds telescopes.

Every remaining vertex lies on an upward path from a leaf above T or from the first parent above T of a small top. Indeed follow children downward from that vertex until reaching a leaf. If the leaf is small, the last small vertex on the reversed path is a top of the prefix; an ordinary prime cannot supply two different parents. Multiple covering makes this an upper estimate. For a small top p, any first parent above T is at least h_p=2p(1+floor((T+1)/(2p)))−1, because its shift is a multiple of 2p.

A leaf above T has l+1=2^b257^c>T+1, b≥1. Sum the inverses of every possible smooth value, allowing composites. For c=0,1,2 the first admissible smooth values are 2^21, 257·2^12 and 257²·2^4; summing the respective b progressions contributes twice the inverse of each. For all c≥3 together, the sum is 257/(256·257³). If I denotes this total, then B(l)−1=2/(l−1)≤[2(T+1)/(T−1)]/(l+1). Thus the product of the envelopes of all large leaves is at most

    L=[1−2(T+1)I/(T−1)]^(−1)=36310787122790400/36310438155316223.

The inequality uses ∏(1+x_i)≤1/(1−Σx_i) for nonnegative x_i of total less than one. The complete infinite part of the forest is covered, independently of its prime count, mark count and height. Every compatible prefix therefore gives the rational upper endpoint m₀ L ∏_(p∈U) B(h_p).

## Exact result and independent replay

The maximum of those 4464 rational endpoints is

    19300967324619053644163399341860247833140445822651106192261120
    /9651363063878018595948467520737561203785924401758343453159343
    <1999817767/1000000000.

This bounds the actual possible M from above and contradicts its lower bound. It is the exact maximum of this certificate's endpoints; no claim that the infinite relaxation attains it is needed. The maximizing prefix is recorded in whole-607-alternative.log.

Run `python3 Whole607Alternative.py` and `python3 AuditWhole607Alternative.py`. The first program uses a least-prime-factor sieve and iterative support enumeration. The second certifies the candidate list by a smallest-missing-prime argument, generating all 862 smooth-multiplier times squarefree-child-subset products up to T+1 and testing possible missing prime labels by exact trial division. It uses an independent recursive traversal of mandatory/optional labels, reproduces the exact maximum above, and also verifies the coarser, separately sufficient upper bound 399972667/200000000 by replacing every unknown-parent bound by B(T) and the large-leaf product by (1−32/T)^(−1). Both programs use integer and rational arithmetic throughout.
