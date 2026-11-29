# Effective prime-index bound from the second-largest factor along one path

Let 257 be the sole repeated odd prime in a unitary-perfect integer, with exponent e≤E. Write a=8m, m odd, on the fixed-257 branch. For a prime ℓ dividing m, set F=(256^ℓ+1)/257. The established seed-valuation result gives v₂₅₇(2^a+1)=1. Thus F>1 has only simple ordinary prime factors. These factors are the roots of its ordinary shift forest. For an ordinary vertex p, its children are the ordinary primes dividing p+1. Ordinary supply has multiplicity one across the full balance. Consequently the ordinary children at a vertex are distinct, no two vertices share a child, and a child cannot also be a source root.

At the top choose the largest prime factor of F. At each vertex follow its largest ordinary child, until there are none. Call the other factors at the top and the other children at the visited vertices the side primes. If every side prime is ≤K, the index ℓ is bounded by an explicit function of E and K. There is no hypothesis on the descendants of side primes or on the number of levels or leaves. This proves an equivalent combinatorial condition for H2 of the divisor-count reduction: uniformly at fixed E, bound the second-largest factor at the top and the second-largest ordinary child along this one path. Give a node with fewer than two children value zero. Conversely, bounded ℓ bounds all vertices in that fibre, since they decrease below F.

**Accounting.** Absorb the initial side primes into an odd denominator M, initially 257 times their product. The chosen root satisfies Mp=2^N+D with N=8ℓ and D=1. At a vertex write p+1=2^b h q, with b≥1, h equal to 257^c times the product of its side primes, and q the chosen child. For a terminal vertex take q=1. Each side prime occurs at most once in the full path accounting, and the total 257 charge is at most E by the original balance. Therefore all cumulative denominators are at most

    H = 257^(E+1) K!.

There are at most E+K steps at which h>1. Choose B≥1 such that 2^B>2H. While N>B and 0<D≤M, one has b<N: otherwise 2^N divides D+M although 0<D+M≤2H<2^N. The exact dyadic valuation of D+M equals b, since Mp+M=2^N+(D+M)=2^b Mhq and Mhq is odd. Consequently b≤B and the child satisfies

    (Mh)q = 2^(N−b) + (D+M)/2^b.

The new carry is a positive odd integer at most M, hence at most Mh. At each vertex so represented, the carry is strictly below the denominator: equality would imply that M divides 2^N, impossible as 257 divides M. Thus p=ceil(2^N/M).

**A forbidden height for each denominator.** On an unchanged-denominator block, the ceiling at every intermediate integer height is a power of two times a prime on that block. Indeed, for an edge p+1=2^b p', one has ceil(p/2^j)=2^(b−j)p' for 1≤j≤b. Composing ceilings of halves relates these to ceil(2^h/M).

There is a periodic class of heights at which the ceiling has an odd prime factor ≤2M. Let h₀ be the least exponent with 2^h₀≥M², and put C=ceil(2^h₀/M). As M≥257 is odd, M<C≤2M. The rounding difference MC−2^h₀ is positive and less than M. If C were a power of two, it would divide 2^h₀ and hence the difference, contradicting C>M. Choose an odd prime q dividing C. Whenever h≡h₀ modulo ord_(Mq)(2), the ceilings of 2^h/M and 2^h₀/M agree modulo q, because their numerators differ by a multiple of Mq. The order is at most Mq≤2M². This makes any unchanged-denominator block consisting entirely of primes >2H span fewer than 2H² heights. This modular-ceiling argument came from an independent Atlas-assisted review of the path argument.

**Quantitative bound.** Put T=ceil(log₂(2H²)), take B to be the least integer with 2^B>2H, and put J=E+K. Every represented prime at height N>T is greater than 2H. Follow the path until the first transition down to height ≤T. The transition exists: at the fictitious child 1 the identity forces 2^(N−b)<Mh≤H. Its parent has height at most T+B. If there is no vertex above T, the initial height is already bounded. Above that last high vertex there are at most J exceptional steps costing at most B each, and at most J+1 unchanged-denominator blocks, each spanning at most 2H² heights. Thus

    8ℓ ≤ T+(J+1)B+2(J+1)H² ≤ 4(J+1)H².

One can take H=257^(E+1) times the product of primes ≤K instead of the factorial bound. That product is ≤4^K: for even K=2k the primes between k and 2k divide binom(2k,k)≤4^k; for odd K=2k+1 the primes strictly above k+1 divide binom(2k+1,k)≤4^k, since the two central coefficients are equal. Induction gives the bound. In particular,

    2ℓ ≤ (E+K+1) 257^(2E+2) 16^K.

If the path has s≥1 side primes in total, one may also take H=257^(E+1)K^s and J=E+s. Thus K≥(2ℓ/(E+s+1))^(1/(2s))/257^((E+1)/s). Every side prime heads a disjoint subtree containing a leaf, in addition to the final leaf on the chosen path. Consequently an unbounded sequence of fibres with at most r≥2 leaves and fixed E has a split whose second-largest prime is at least a constant (depending on E,r) times ℓ^(1/(2(r−1))). In particular the smaller arm of a two-leaf fibre has root at least a constant times √ℓ.

For fixed E the largest side prime is therefore at least log₂(ℓ)/4−O_E(log log ℓ) along unbounded prime indices. To see the stated error term, it suffices to consider K≤log₂(ℓ); larger K already satisfy the bound. A single-leaf fibre has K=0, so the same calculation gives the explicit index bound 2ℓ≤(E+1)257^(2E+2). The argument leaves open whether there is a uniform upper bound on the side primes in actual solutions. [Divisor-count reduction and H2](https://github.com/lefttosolve2/open-math-agents/pull/64262)
