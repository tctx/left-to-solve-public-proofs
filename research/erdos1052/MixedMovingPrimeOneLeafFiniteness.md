# A fixed mixed cofactor allows only finitely many one-leaf prime extensions at fixed charge

Fix an odd positive integer d₀ and a bound e on the total 257-adic charge. Write Q=rad(d₀) and t=d₀/Q. For a fresh odd prime ℓ not dividing d₀, consider the binary divisor fibre with seed Φ_{2d}(256), where d=d₀ℓ. In the squarefree ordinary forest of the original balance, only finitely many such ℓ can give this fibre a single leaf. The threshold depends on both d₀ and e. The conclusion places no upper bound on ℓ when arbitrary branching is allowed.

The argument below is a mathematical proof. The accompanying Lean source BinaryEvenRadicalFork certifies the even-support case independently.

## A prime path with a sparse leading term

Fix positive odd M₀ and a nonnegative integer e. Suppose a finite path of odd primes ends at a sentinel 1 and satisfies

    pᵢ + 1 = 2ᵇⁱ 257ᶜⁱ pᵢ₊₁,     bᵢ ≥ 1,     cᵢ ≥ 0,     Σ cᵢ ≤ e.

The primes strictly decrease because (p+1)/2<p for p>1. Suppose M₀p₀=2ᴴ+E with E a positive integer. We prove that H−ceil(log₂ E) is bounded in terms of M₀ and e alone. The size of the initial residual E may vary without bound.

Put M*=M₀257ᵉ, S=M*+1. Choose J≥1 with 2ᴶ>2M*+1. Let Bᵢ be the total of the b values before vertex i and Mᵢ be M₀ times 257 to the total spent charge. Write Rᵢ=H−Bᵢ and Dᵢ=Mᵢpᵢ−2ᴿⁱ whenever Rᵢ≥0. If Dᵢ+Mᵢ lies strictly between 0 and 2ᴿⁱ then

    bᵢ = v₂(Dᵢ+Mᵢ) < Rᵢ,     Dᵢ₊₁ = (Dᵢ+Mᵢ)/2ᵇⁱ.

Indeed Mᵢ(pᵢ+1)=2ᴿⁱ+Dᵢ+Mᵢ, and the factor multiplying 2ᵇⁱ at this edge is odd, including at the sentinel. Along all such shifts, induction gives

    0 < Dᵢ ≤ E / 2ᴮⁱ + M*.

For the induction, divide the preceding bound plus Mᵢ by 2ᵇⁱ and use bᵢ≥1.

Let h=ceil(log₂ E). We may assume H−h>2J+2. Until Bᵢ≥h, one has Dᵢ+Mᵢ≤2^(h−Bᵢ)+2M*≤2^(h−Bᵢ+J)<2ᴿⁱ. Hence the next B is at most h+J. Such a vertex is ordinary since 2ᴿⁱ>M*. The path must cross B≥h because it is finite and B increases at every edge. At its first crossing R≥H−h−J and 1≤D≤S. When h=0 take the initial vertex as the crossing.

Thereafter, while R>J, the current vertex is a prime, 0<D+M≤2M*+1<2ᴶ, and b≤J. The next D is again in [1,S]. Stop at the first R≤J. If this is the sentinel, take its preceding ordinary prime as the bottom instead. The bottom always satisfies R≤2J and p≤Y₀=2^(2J)+S. All intervening shifts have b≤J.

Consider any consecutive run of uncharged shifts in this interval, ending at a prime y. In the descending direction the denominator M is fixed, and D ↦ (D+M)/2^v₂(D+M) determines both the next D and b. The visited D values lie in [1,S]. A sequence of more than S edges therefore has an initial part of length at most S and a periodic continuation with period L≤S. This only requires deterministic transitions along the run. In the ascending direction each full period from the bottom gives the same affine transformation x ↦ 2ʷx−v, independently of its starting x. It permutes the residues modulo the odd prime y. The orbit of 0 thus returns to 0 after at most y periods. If the run contained that many full periods after its transient, a strictly larger prime on the same run would be divisible by y. Consequently its length is at most S(y+2).

This also gives an explicit size bound. From a bottom prime y≤Y, a run has top at most 2^(J S(Y+2))Y. An additional marked ascending step multiplies this bound by at most 2ᴶ257ᵉ. There are at most e marks and e+1 unmarked runs. Iterate

    Y ↦ 2^[J(1+S(Y+2))] 257ᵉ Y

e+1 times from Y₀, obtaining a constant Y*. The prime at the crossing is at most Y*. Since 2ᴿ=M p−D≤M*Y*, we conclude

    H−ceil(log₂ E) ≤ J + ceil(log₂(M*Y*))

whenever the initial gap exceeds 2J+2. This proves the uniform sparse-leading bound.

## Application to mixed binary seeds

A squarefree source with exactly one ordinary leaf has one prime root and a single chain of ordinary children, ending at 1. Distinct roots and children have disjoint descendant sets, and each nonempty subtree has a leaf. Factorization of each p+1 gives exactly the displayed path equation. The sum of its local charges is at most the total charge e in the original balance.

If Q has odd prime-factor count, Qℓ has positive even prime-factor count and the verified even-radical obstruction gives two leaves for every ℓ. Otherwise put P(z)=Φ_{2Q}(z). The radical substitution and the fresh-prime cyclotomic identity give the exact seed

    F = P(2ᴺ) / M₀,     N=8tℓ,     M₀=P(256ᵗ).

Here M₀ is a fixed positive odd integer. If Q=1, P(z)=z+1 and E=1 with H=N. For nontrivial Q of even prime-factor count, P is monic of degree n=φ(Q), and its coefficient of degree n−1 is −μ(2Q)=+1. For completeness this coefficient follows by factoring z^(2Q)−1 over its primitive roots, or by expanding the cyclotomic Möbius product at infinity to first order. Consequently P(2ᴺ)=2^(nN)+E, where E>0 for all sufficiently large N and E≤C·2^((n−1)N) for some constant C depending only on Q. For example take C equal to the sum of the absolute values of the nonleading coefficients. Thus H−ceil(log₂ E)≥N−ceil(log₂ C), which tends to infinity with ℓ. The sparse-leading bound forbids a one-leaf path for all sufficiently large ℓ.

No uniformity in the fixed cofactor or charge has been used. The deduction also covers an individual binary fibre on any arm where the stated squarefree forest and charge balance hold.
