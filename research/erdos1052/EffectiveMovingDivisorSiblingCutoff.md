# An effective large-sibling cutoff for every binary divisor label

Fix E≥1 and K≥2. On the sole-repeated-257 branch with a=8m, m odd and e≤E, there is an effectively computable N(E,K) such that every positive divisor d∣m with d>N(E,K) forces two distinct ordinary seed roots above K or two distinct immediate ordinary children above K at some vertex of its canonical fibre. This includes composite and nonsquarefree d and does not assume bounded width.

The construction below strengthens [MovingDivisorLargeSiblingPair.md](MovingDivisorLargeSiblingPair.md) by giving one finite recursion over whole prime powers. For the original supply balance we use the divisor-count result τ(m)≤e of [Fixed257Divisors.md](Fixed257Divisors.md), the pointwise exclusion of a unary unmarked fibre from [CyclotomicLeafBudget.md](CyclotomicLeafBudget.md), and the positive-sign fork from [BinaryEvenRadicalFork.lean](BinaryEvenRadicalFork.lean). As usual 97 is impossible because 97+1=2·7² and ordinary supply is squarefree. On this physical branch the binary seed has 257-valuation exactly one, already supplied by F₁=257. Consequently every F_u with u>1 dividing m is coprime to 257. Equivalently 257 cannot divide m, also directly by LTE.

## Uniform leading estimate at one stage

Write d=u v with gcd(u,v)=1, with v>1. Let ℓ be the least prime divisor of v and put F_j=Φ_{2j}(256). For the three possible values of μ(v) take the integers

| μ(v) | A | M₀ | H |
|---|---:|---:|---|
| 1 | F_u | 1 | 8(φ(d)−φ(u)) |
| −1 | 1 | F_u | 8(φ(d)+φ(u)) |
| 0 | 1 | 1 | 8φ(d) |

All H are positive because φ(v)≥2. In the cyclotomic Möbius product for F_d/2^(8φ(d)), the terms indexed by divisors of u account exactly for the displayed normalization. Each remaining exponent j≥ℓ occurs at most once and its Möbius exponent has absolute value at most one. Consequently the absolute value of log(M₀F_d/(A·2ᴴ)) is at most Σ_{j≥ℓ}256^(−j)<2·256^(−ℓ). Since |exp(x)−1|≤2|x| for |x|≤1/2, writing E₀=M₀F_d−A·2ᴴ gives

    0 < |E₀| ≤ 4 A · 2^(H−8ℓ).

Nonvanishing holds by parity. Therefore G=H−ceil(log₂|E₀|) satisfies G≥8ℓ−ceil(log₂(4A)).

## Excluding the exact collapse, including unary fibres

Assume there is no large sibling pair. If there is a root above K, follow that unique large root and the unique large child whenever one exists, and then continue to any terminal prime. If there is no large root, take any root-to-leaf path. Such a path exists because F_d>1 and the forest is finite. In this case all vertices are at most K. The product of all omitted roots and immediate off-path children divides K! by their distinctness. Include these factors and previously spent powers of 257 in the path denominator M, initially also including M₀. It stays odd and M≤M*=M₀ K! 257ᴱ. For p on the path use the offset D=Mp−A·2ᴿ, where R counts remaining dyadic shifts from H.

A collapse D+M=0 would give M(p+1)=A·2ᴿ. We exclude it whenever R≥0.

* If μ(v)=−1, then A=1 and M contains the odd factor M₀=F_u>1, which cannot divide a power of two.
* If μ(v)=0, then A=1, forcing M=1 and p+1=2ᴿ. No omitted root, side child or charge has occurred. The path ends here without any ordinary child or 257 charge. The fibre would be unary and entirely unmarked.
* If μ(v)=1 and u>1, then A=F_u>1 is a fixed seed coprime to 257. All its prime factors are ordinary roots in the disjoint u-fibre, and none can occur as a side factor, a 257 charge or a child of p in the d-fibre. In M(p+1)=A·2ᴿ every prime factor of A must divide M or p+1, a contradiction.
* If μ(v)=1 and u=1, then A=257. No ordinary side factor can divide M or p+1, so the entire fibre is unary. But d is squarefree with positive even prime-factor count. The verified positive-sign fork excludes this.

Thus every available shift meets the noncollapse condition, without a compactness argument for unary paths.

## A computable bound for the next prime

For completeness, put W=K!, S=M*+1, a₀=2S+1 and choose J≥1 such that 2ᴶ>2M*+1. Start Y at A·2^(2J)+S and iterate the following map E+W+1 times, obtaining Y*:

    Y ↦ 2^[J(1+a₀(Y+2))] 257ᴱ W Y.

Then define L=max(2J+2, J+ceil(log₂(M* Y*+S))). The signed prime-path argument of [MixedMovingPrimeSideProduct.md](MixedMovingPrimeSideProduct.md) gives G≤L. Its steps are summarized in [MovingDivisorSideProduct.md](MovingDivisorSideProduct.md), including the changes for leading coefficient A: the signed shift is valid because A is odd, the bottom prime is at most A·2^(2J)+S, and the upper crossing satisfies 2ᴿ≤A·2ᴿ≤M*Y*+S. With noncollapse established for all four cases, that proof covers the whole chosen path, even if it has no side factor.

In particular the least remaining prime satisfies

    8ℓ ≤ L + ceil(log₂(4A)).

For fixed u, compute this right-hand side for all three rows in the table, taking the maximum. It depends only on u,E,K.

## Recursion

Start with u=1. From a state u take as children u·ℓʰ for all primes ℓ within the preceding cap, not dividing u, and 1≤h≤E−1. Include each state itself among the possible completed labels. Stop after E−1 levels. The resulting tree is finite and computable; N(E,K) can be taken as the largest state. Indeed Ω(d)≤τ(d)−1≤E−1, and when d=u v is actually present we move the complete power ℓʰ∥v into u. The estimate supplies exactly the required bound on that next prime. When none remain, u=d is recorded.

The thresholds here are enormous and the result gives a structural reduction. To bound m at fixed e it is now enough to bound the smaller of each pair of seed roots, and of each pair of ordinary siblings in the fibres of arbitrarily large divisor labels. The simultaneous growth of both ordinary children remains open.
