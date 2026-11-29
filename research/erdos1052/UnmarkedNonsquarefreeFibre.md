# An odd-ω nonsquarefree binary divisor fibre must spend a 257

Write the binary exponent as a=8m, with m odd, 3∤m. Assume 2^a+1 is squarefree and contains 257 exactly once. Every ordinary prime except 3 and 5 is 1 modulo 3. Each ordinary prime has a unique incoming supply. Fix a divisor d>1 of m and set k=rad(d), v=d/k, X=256^v, D=φ(k). Its ordinary seed-root product is P=Φ_(2k)(X). Suppose v>1 and μ(k)=−1. Then at least one shift in this fibre's forest is divisible by 257. The proof allows any finite number of roots, leaves, and branch points.

## Cyclotomic mass

Set u=1/X. Since 3∤m, the least prime divisor of m is at least 5, so X≥256^5=2^40. The Möbius product reads

    P/X^D = Q/(1+u),      Q=∏_(w|k,w>1)(1+u^w)^μ(k/w).

If l is the least prime dividing k, the factor at w=l has positive exponent. For nonnegative a_i with sum A<1, expansion of the product gives ∏(1+a_i)≤1/(1−A). Discarding factors in the appropriate direction therefore gives

    (1+u^l)(1−u^(l+1)/(1−u)) ≤ Q ≤ 1/(1−u^5/(1−u)).

At u≤1/256, the left side is strictly greater than 1, and the right side is strictly less than 1+u. In particular X^D/2<P<X^D.

If the fibre is unmarked, multiplying all its local shift equations cancels each ordinary child exactly once, whether or not a vertex has multiple children. The Euler product M over all its ordinary vertices is exactly 2^S/P for an integer S. It satisfies 1<M<2 because the total solution product is 2 and at least the other nontrivial seed factor remains. Consequently 2^S=X^D and M=(1+u)/Q. The inequalities above imply

    1+u−3u^5 ≤ M < 1+u.

In particular each ordinary vertex q is greater than X, since 1+1/q≤M<1+1/X. Every such q is 1 modulo 3.

## Geometric and branch bounds

Each unmarked leaf has the form q_s=2^s X−1 for a positive odd integer s. Its exponent is odd because q_s≡1 modulo 3, while log₂X is even. Distinct leaves give distinct s. A vertex will be called pre-merge if its entire downward subtree has exactly one leaf. These vertices form disjoint initial paths upward from the leaves, each ending before the first parent with at least two children. There is exactly one such decomposition even in a forest with many roots.

For a pre-merge parent of x the recurrence is q=2^b x−1 with b odd: the unmarked parent and its only child are both 1 modulo 3. Along the path from q_s, put t=s plus the sum of these b. Every pre-merge vertex has form 2^t X−H with 1≤H<2^t. At the leaf H=1. The next H is 2^b H+1<2^(t+b) by integrality and b≥1. Give the vertex weight 2^(−t), and let W be the sum over pre-merge vertices. Each leaf contributes at most 2^(1−s); hence W≤4/3, independently of the number of leaves. Their reciprocal sum is strictly larger than W/X and at most W/(X−1).

To bound the reciprocal mass of all other vertices, cover them by the paths starting at each leaf's first merge and continuing to its root. A vertex covered more than once only enlarges this upper bound. If q is the first merge above leaf q_s, the child on this path is at least q_s. There is a different child greater than X, and q+1 is divisible by twice their product. Thus q−1≥2X q_s. Every subsequent parent of x is at least 2x−1. The reciprocal sum of this whole path is at most 2/(q−1)≤1/(X q_s). Summing over distinct positive odd s bounds the total merged reciprocal mass by 2/(3X(X−1)). The parity of a branch's shift is never used.

Writing A for the reciprocal sum of all fibre vertices, these estimates give

    W/X < A ≤ (W+2/(3X))/(X−1) ≤ 2/X,       XA−W ≤ 2/(X−1) ≤ 3/X.

The ordinary Euler product satisfies 1+A≤M≤1/(1−A). Since A≤1/2, it follows that X(M−1)≤XA+2XA²≤W+11/X. The cyclotomic lower bound gives X(M−1)≥1−3/X⁴. Together with M<1+1/X and A>W/X, this proves

    1−12/X ≤ W < 1.

## Exact grid obstruction

Let N=20, T=2^N, and let W_N sum just those pre-merge weights with t≤N. Then T W_N is an integer. Each of the at most ten leaves with s≤N has strictly increasing cumulative exponent, so its unresolved normalized weight is at most Σ_(t>N)2^(−t)=1/T. The remaining leaves have s≥21 odd; the sum of their entire possible path weights is at most Σ_(s≥21 odd)2^(1−s)=4/(3T), with no bound on their number. Thus

    T−(10+4/3)−12T/X ≤ T W_N < T.

Since X≥2^40, this integer is in [T−13,T−1].

The standalone VerifyUnmarkedNonsquarefree.py calculates exact possibilities modulo 3·5·7·11·13·17 for each of the ten possible starting leaves. A leaf may be absent, and a path may stop at any vertex as required when it reaches a merge. Starting with q_s≡2^s X−1, it enumerates all positive odd widths b with t+b≤20 and q_parent≡2^b q−1. All actual vertices exceed X and must be 1 modulo 3 and nonzero modulo the five other primes. The value X depends only on v modulo 15 here, as 256^15≡1 modulo that full modulus. The script includes all ten residue classes not divisible by 3. It combines rows independently, allowing even combinations that could collide in the true forest. A partial sum is discarded only if already ≥T or if adding the maximum possible contribution from every remaining row still gives less than T−13. The surviving set is empty for each v. This contradicts the preceding grid bound.

## Consequence for the binary exponent

If μ(k)=+1, the same Möbius dominance calculation gives 1<P/X^D<1+1/X: the factor at 1 is positive and that at the smallest nontrivial divisor is negative. This holds even when d is squarefree (X=256). An unmarked such fibre would have M=2X^D/P>2/(1+1/X)>√2. At most one fibre of this kind can be unmarked because different fibres have disjoint ordinary trees and the whole Euler product is 2.

For m>1 there are exactly 2^(ω(m)−1) nonempty squarefree divisors with an odd number of prime factors. All remaining nontrivial fibres except at most one require separate marks. With J=j−1 the total binary 257 budget, this yields

    τ(m) ≤ J+2^(ω(m)−1)+2 ≤ 2J+4,

where the second inequality uses τ(m)≥2^ω(m) and the first inequality. For m=1 the last bound is immediate. No upper bound on the number of binary leaves or on m is assumed. This result bounds its divisor count, not the largest possible prime divisor.
