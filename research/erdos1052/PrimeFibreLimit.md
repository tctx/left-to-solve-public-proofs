# Two possible infinite configurations in a prime-index fibre

Suppose a sequence on the repeated-257 branch has fixed exponent e and an unbounded sequence of primes ℓ dividing m=a/8. Pass to a subsequence with ℓ strictly increasing. Consider the full ordinary descendant forest of the roots of F=(256^ℓ+1)/257. Each ordinary prime in a forest occurs only once, and every ordinary prime dividing p+1 is a child of p. Then along a subsequence at least one of the following holds in the limiting forest:

* Infinitely many distinct Mersenne primes persist as leaves.
* Two disjoint infinite increasing prime paths persist. Outside finite prefixes both paths are unbranched, and each consecutive pair satisfies p_next+1=2^b p, b≥1.

Here persistence means eventual membership along the same subsequence for each individual vertex. No assumption on the widths of the original finite forests is needed.

**Mass limit.** Let M be the Euler product of (p+1)/p over a fibre, S the sum of its dyadic exponents, and C its total 257-charge. Cancellation gives
(1+256^(−ℓ))M=2^(S−8ℓ)257^(C+1).
The original balance gives C≤e and 1<M≤2. Thus C and S−8ℓ take only finitely many values. Stabilize them, obtaining a fixed rational T on the right. Stabilize the membership of every individual prime by diagonal extraction. On the dyadic shell 2^s≤p−1<2^(s+1), assigning each prime a descendant leaf is injective: two ancestors of the same leaf are comparable and their shifted sizes at least double. There are at most e charged leaves and at most s+1 uncharged leaves below the shell ceiling. Hence the logarithm of the Euler product above shell t is bounded uniformly by (2e+2t+4)2^(−t). This tends to zero, so the limiting Euler product equals T.

The limit is infinite. A finite limit with product T would eventually be contained in every approximating fibre; its product would then be at most M, whereas M=T/(1+256^(−ℓ))<T.

**Limit graph.** The children of any persistent vertex are determined by the finite factorization of p+1 and persist as well. Every vertex descends to a leaf by strict decrease. At most e vertices in the limit have positive 257-charge, since any finite collection persists simultaneously. All uncharged leaves have p+1 a power of two. Thus infinitely many leaves imply the first alternative.

If the number of leaves is finite, every vertex belongs to the upward chain of at least one of them, since each child has at most one parent. Two such chains either stay separate or agree forever after their first meeting. There are finitely many meetings and endpoints. After deleting a finite initial part, the remaining graph is a finite disjoint union of infinite unary rays, uncharged after their last marked vertices. If only one ray remained, its infinite Euler product would be rational by division of T by the finite prefix factors.

For such a ray write u_(i+1)=2^(b_i)u_i−1, s_0=0, s_(i+1)=s_i+b_i. Its product through u_i telescopes to 2^s_i(u_0+1)/u_i, and u_i/2^s_i=u_0−Σ_(j=1)^i 2^(−s_j). Rationality forces the infinite binary expansion with ones at the s_j to be eventually periodic, including the possible all-ones tail. The gaps b_i are then eventually periodic. One period acts as x↦2^d x−h, a permutation modulo the odd prime u at the start of that period. Some positive iterate returns to 0 modulo u, producing a later, larger prime divisible by u. This contradiction proves the second alternative.

A bound on ℓ still requires ruling out both alternatives, including configurations where the Euler products on several irrational rays have rational product. This is a paper deduction from the ordinary forest identities and the uniform Euler tail.
