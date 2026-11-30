# Growing side products for every moving binary divisor at bounded charge

In the ordinary repeat-257 balance, let a=8m with m odd and suppose the repeat exponent e is bounded. Consider a sequence of binary divisors d∣m with d tending to infinity. In its canonical ordinary forest choose any path downwards from a seed root to a terminal ordinary prime. Multiply all the other seed roots and all the immediate ordinary off-path children of path vertices. The minimum of this side product over path choices tends to infinity. In particular, in a moving two-leaf fibre with one prime seed and one fork, the smaller as well as the larger of its two immediate children tends to infinity.

The new step below concerns forests which genuinely branch or have multiple roots. It applies without a bound on their number of leaves. The pure unary case uses the separate result in [MovingDivisorFibres.md](MovingDivisorFibres.md).

## The fixed leading coefficient

The bound τ(m)≤e from [Fixed257Divisors.md](Fixed257Divisors.md) bounds the number of prime divisors and their multiplicities. On a subsequence write d=u v with u fixed and every prime dividing v tending to infinity. We may stabilize μ(v) in {−1,0,1}. Here u or its complement of fixed primes can be trivial. Put F_j=Φ_{2j}(256).

Cyclotomic inversion gives

    F_d / 2^(8φ(d)) = ∏_{w∣d} (1+256^(−w))^μ(d/w).

In the factors with w∣u the exponent equals μ(v)μ(u/w). Their product is exactly (F_u / 2^(8φ(u)))^μ(v). Every other w is at least the least prime dividing v. Its total absolute log contribution tends to zero, bounded by the sum of 256^(−w) over all integers beyond that least prime. Consequently there are fixed odd A,M₀ and integers H→∞ with

    M₀ F_d = A·2ᴴ + E,           H−ceil(log₂|E|) → ∞.

For μ(v)=1 take (A,M₀,H)=(F_u,1,8(φ(d)−φ(u))). For μ(v)=−1 take (1,F_u,8(φ(d)+φ(u))). For μ(v)=0 take (1,1,8φ(d)). E is nonzero by parity. Every ordinary prime in the moving fibre is coprime to A. Indeed A is either 1, the nonordinary prime F₁=257, or the seed of a disjoint fixed fibre u>1.

## The only exceptional signed shift

Suppose a path has side product at most W along an infinite subsequence and that the fibre has at least two leaves. Absorb the other roots into the initial denominator M₀ and each off-path child product and each local power of 257 into the accumulated denominator M at its shift. Then M≤M₀ W 257ᵉ. Use the signed offset

    D = M p − A·2ᴿ,

where R=H minus the cumulative dyadic exponents. A shift with exponent b propagates D to (D+M)/2ᵇ when b≤R. The dyadic crossing argument in [MixedMovingPrimeSideProduct.md](MixedMovingPrimeSideProduct.md) only needs A odd, a bound on M, and nonvanishing of D+M. The new issue is the possibility D+M=0 when M₀=1.

That equality would say M(p+1)=A·2ᴿ. Every previous side prime, including every omitted seed root, divides the odd M and so would divide A. Every ordinary child of p, whether selected or omitted, divides p+1 and so would likewise divide A. Neither can occur, by disjointness from A. Thus the current vertex is terminal and no previous vertex had a side factor. There was only one seed root. The entire forest would be unary, contrary to the present assumption. This proves nonvanishing at every ordinary vertex.

For clarity, the rest of the signed proof is unchanged with leading coefficient A. If 0<|D+M|<2ᴿ, parity gives b=v₂(|D+M|)<R. The invariant |D|≤|E|/2ᴮ+M* holds for cumulative shift B and M*=M₀W257ᵉ. Near the first B≥ceil(log₂|E|), R still tends to infinity whereas |D|≤M*+1. The sentinel cannot appear early since at it A·2ᴿ≤M+|D|. Continue until R is bounded. The bottom prime is now at most A·2^(2J)+M*+1 for fixed J with 2ᴶ>2M*+1. There are boundedly many exceptional shifts and, on unexceptional runs, boundedly many signed residual states. A full periodic block read in reverse permutes the residue classes modulo its bottom prime. Too many repeats would produce a strictly larger prime divisible by that prime. Therefore the prime at the initial crossing is bounded uniformly, contradicting A·2ᴿ=M p−D→∞.

This proves side-product growth for every genuinely branching moving fibre. For the remaining unary fibres, the proof in [MovingDivisorFibres.md](MovingDivisorFibres.md) uses a bound on total binary leaves to obtain bounded τ(m) and hence a stable divisor pattern. Here τ(m)≤e already gives that input. All other parts of its single-path proof use only the charge bound and the ordinary balance. In its final empty-prefix case every prime in the unary fibre tends to infinity. A prime 2 modulo 3 cannot then occur because it would have the ordinary child 3 in the same fibre. Thus the cited unary exclusion applies. Combining the two cases proves the stated result.

This argument is a paper proof. For the signed residual update itself see the kernel-verified [MixedSignedSparseStep.lean](MixedSignedSparseStep.lean). The case with two simultaneously unbounded child primes remains open.
