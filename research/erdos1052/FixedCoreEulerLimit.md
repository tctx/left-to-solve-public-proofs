# A uniform tail for ordinary primes at fixed odd powerful core

Fix an odd powerful core K. Write P for the simple odd prime factors of a unitary perfect number, a for the exponent of 2, and V for the sum of the unitary divisors of K. Thus P is disjoint from the primes of K and
$$
 (1+2^{-a})\prod_{p\in P}(1+1/p)=2K/V.
$$
The following estimates hold for every such P, independently of a and of the number of primes congruent to 3 modulo 4.

**Dyadic shells.** Put M=floor(log₂ K). For every integer s≥1,
$$
 \#\{p\in P:2^s\le p-1<2^{s+1}\}\le M+s+1 .
$$
Indeed, form the directed forest with an edge from p to every r in P dividing p+1. Because each r is odd, r−1≤(p−1)/2. In the integer balance, r has exponent one on the right, so it has at most one supplying parent. Starting from any shell vertex, choose a path down to a leaf. Two distinct shell vertices cannot choose the same leaf: all its ancestors are comparable and their shifted sizes at least double on each upward edge.

A leaf q has no ordinary odd prime dividing q+1. Every odd prime of q+1 therefore divides K by the integer balance. If q+1 is not a power of two, its gcd with K is at least two. Across all such leaves the product of these gcds divides K: for each odd prime r of K the total valuation of all shifts is at most its valuation in K. Thus there are at most M such leaves in total. Every other leaf has q+1=2^b with b≥2, each b giving at most one leaf. Since q≤p≤2^{s+1} and s≥1, b≤s+1. This gives the shell estimate (even one fewer unmarked leaf suffices).

**Uniform tail.** For t≥1 the sum of 1/p over p−1≥2^t is at most
$$
 \sum_{s\ge t}(M+s+1)2^{-s}=(2M+2t+4)2^{-t}.
$$
The same bound holds for the logarithm of the tail Euler product, by log(1+x)≤x.

**A necessary infinite configuration.** If fixed K admits solutions with unbounded a, take a sequence with a tending to infinity, and extract a subsequence on which membership of every fixed prime stabilizes. Call its limit S. The uniform tail bound permits passage to the limit in the logarithmic Euler product, hence
$$
 \prod_{p\in S}(1+1/p)=2K/V.
$$
S must be infinite. Otherwise eventually all of S occurs in P, and the factor 1+2^{-a}>1 makes the finite balance strictly exceed its target. The limit retains downward closure for every ordinary child, uniqueness of supplying parents when present, and the cap M on marked vertices. A parent supplying a fixed prime can escape to infinity along the sequence.

**Infinitely many persistent wide primes.** In fact, S contains infinitely many primes p≡3 modulo 4. Suppose their number were finite. Every leaf of S either is marked or has q+1=2^b with b≥2, hence is wide, so there are finitely many leaves. Every vertex descends to one of them since labels decrease. The ancestors of each leaf form a single upward path since parents are unique. A branching vertex consumes at least one extra leaf: more formally any finite collection of branching vertices and their children can be extended downward to a finite forest of paths ending at actual leaves (include all descendants of the chosen vertices). This bounds the number of branching vertices by the total number of leaves. There are therefore finitely many branching, marked, or wide vertices. Beyond them any infinite upward path obeys p+1=2q for its unique child q: the odd part has a single ordinary prime of exponent one, there is no core divisor, and 4 does not divide the shift. (The exponent-one property follows from the balance and persists.) Starting at an odd prime q, the resulting upwards labels are 2^i(q−1)+1. At i=q−1 the label is divisible by q by Fermat's little theorem and strictly larger than q. This rules out an infinite path, whereas an infinite set covered by finitely many leaf ancestries requires one.

Thus unbounded binary exponents at fixed K would require infinitely many individual wide primes that persist simultaneously in one limiting configuration. The shell estimate supplies a uniform error bar for finite support enumeration. The argument leaves open whether an infinite configuration can attain the required rational product.

The supplier identities are the ones used by @adammcarter in PR 1834. The mark budget has a separate Lean proof in GeneralCoreMarkBudget.lean. The limiting argument here is a mathematical proof on paper.
