# A fixed mixed cofactor forces wide primes in prescribed finite intervals

Fix an odd positive d₀, an upper bound e on the total 257 charge, and Y≥2. There is an effective t=t(d₀,e,Y) such that for every sufficiently large fresh prime ℓ, the canonical binary divisor fibre of d₀ℓ contains an ordinary prime p≡3 mod 4 in (Y,2ᵗ]. In particular its number of such primes grows without bound as ℓ grows, regardless of the number of seed roots, forks or leaves.

For d₀=1 the localized result is already established in [LargestPrimeFibreWidth.md](LargestPrimeFibreWidth.md). The following argument treats mixed factors and both signs of the correction in the seed.

Put Q=rad(d₀), t₀=d₀/Q, P(z)=Φ_{2Q}(z), M₀=P(256ᵗ⁰), n=deg P and N=8t₀ℓ. The seed is P(2ᴺ)/M₀ by cyclotomic substitution. The integer M₀ is odd and greater than 3. Indeed P has constant coefficient 1, and all its complex roots have absolute value one, so at z≥256 its absolute value is at least (z−1)ⁿ. Write C₀ for the sum of the absolute values of the nonleading coefficients of P. Then γ=P(2ᴺ)/2ⁿᴺ satisfies |γ−1|≤C₀/2ᴺ.

Let M be the Euler product of the primes in the fibre, S its total dyadic shift, and c≤e its 257 charge. Cancellation of ordinary children gives the exact identity

    M γ = A,     A = 2^(S−nN) M₀ 257ᶜ.

The global balance implies 1≤M≤2. Take N large enough that |γ−1|≤1/2. Then 1/2≤A≤3, hence S<nN because M₀>3. In lowest terms A has an even power-of-two denominator B≤2M₀257ᵉ and odd numerator M₀257ᶜ. Every finite ordinary Euler product H has odd denominator, so equality A=H is impossible even when the seed correction is negative.

Use the elementary shell and truncation bounds of [FixedCoreEulerLimit.md](FixedCoreEulerLimit.md) and [EffectiveWidePrimeIntervals.md](EffectiveWidePrimeIntervals.md) inside the fibre. Here is the specialization. Start U₀=2 and repeat 2(e+Y) times

    Hᵢ = max(3,Y,2·257ᵉ·(Uᵢ!)),     Uᵢ₊₁ = 1+Hᵢ·2ᴴⁱ.

Call the final bound F. If (Y,2ᵗ] has no wide vertex, the downward closed truncation to p≤2ᵗ has at most Y wide vertices, e marked vertices, and e+Y leaves. It consequently has at most 2(e+Y) vertices that are wide, marked or branching. At a narrow exceptional vertex the shift is twice the product of its distinct ordinary children times at most 257ᵉ. Processing exceptional vertices in increasing order bounds the next exceptional vertex by Hᵢ. The intervening unary narrow string above p has successive labels 1+2ʲ(p−1) and must stop before j=p−1, by Fermat. This bounds the entire truncation by F.

The truncated Euler product H then has odd denominator at most F!. By the non-equality above,

    |A−H| ≥ 1/(2M₀257ᵉ F!).

On the other hand the Euler log tail above 2ᵗ is at most (2e+2t+4)/2ᵗ. In fact at most e+s+1 ordinary vertices lie on shell 2ˢ≤p−1<2^(s+1) because distinct shell vertices have disjoint sets of terminal leaves, among which at most e are charged and the others have the form 2ᵇ−1 below the shell ceiling. Since M≤2, the absolute mass tail M−H is at most twice this log tail. Therefore

    |A−H| ≤ 2 C₀ / 2ᴺ + 2(2e+2t+4)/2ᵗ.

Choose t with 2ᵗ≥Y and the second term strictly below 1/(4M₀257ᵉ F!). Choose N large enough for the first term to satisfy the same strict bound, and for C₀/2ᴺ≤1/2. The last two inequalities contradict each other. Iterating the interval construction from its last upper endpoint yields any fixed number of pairwise disjoint compulsory intervals within this same moving fibre.

This is a paper deduction. It controls the occurrence of wide primes inside the mixed fibre. It does not bound their number from above or bound the moving index by itself.
