# A leaf bound for every binary cyclotomic factor

Let a=8m with m odd, on the repeat-257 branch of Erdős #1052. Assume that 256^m+1 is squarefree, that 257 occurs once in it, and that the ordinary odd factors have unique supply. In the binary forest a vertex p has as children the ordinary primes dividing p+1. Ordinary primes exclude 2 and 257. A mark is a vertex with 257 dividing p+1. Assume 97 is absent, as in the assignment: 97+1=2·7² and 7 is simple. Write B for the number of leaves, τ(m) for the divisor count, and j=1+Σv₂₅₇(p+1) over this forest. Then

    B + j ≥ 2τ(m) − 1.

The minimum possible leaf count is τ(m)−1. If that minimum is attained, then for every fixed j there are only finitely many possible a, even without an a priori bound on τ(m).

## The arithmetic obstruction

The order of 256 modulo 97 is 6. In fact 256³≡−1 and 256≢−1 modulo 97. Thus 3∤m, since otherwise 97 would occur in the binary seed. The factors of 256^m+1 are Φ_(16d)(2) over d|m. The one at d=1 equals 257. They are all greater than one and are pairwise coprime by squarefreeness.

Fix d>1 and set k=rad(d), h=d/k, x=256^h, y=1/x, N=φ(k), and P=Φ_(16d)(2)=Φ_(2k)(x). To see the last equality, the orders of primitive roots after raising them to the power 8h change from 16d to 2k, and all primes in 8h already divide 2k. Equivalently, expand both sides by the cyclotomic product. All prime divisors of k are at least five. By Möbius inversion,

    P/x^N = ∏_{t|k} (1+y^t)^μ(k/t).

We give bounds uniform in the number of divisors. For a finite selection of positive terms z with sum at most S<1, any product of (1+z) or its reciprocal lies between 1−S and 1/(1−S). This follows by multiplying 1−z ≤ 1/(1+z) and using ∏(1−z)≥1−Σz. For the factors at t>1 we may take S=y⁵/(1−y).

* If μ(k)=−1, the first factor is 1/(1+y). The full product lies strictly between 1−y and 1−y+y²: the first inequality follows from S<y², the second from S<y³/(1+y³). Both hold for 0<y≤1/256. Therefore ceil(P/x^(N−2))=x²−x+1.
* If μ(k)=+1, the first factor is 1+y. Let l be the least prime factor of k. The factor at l is 1/(1+y^l). The sum of all later powers is at most S'=y^(l+1)/(1−y)<y^l/(1+y^l). Thus the product of all factors starting at l is strictly below one. The complete product is also at least (1+y)(1−S)>1. Therefore ceil(P/x^(N−1))=x+1.

Both ceilings are odd. Since gcd(h,6)=1, x has order 6 modulo 97, so x²−x+1 is divisible by 97. And since h is odd, 257 divides x+1.

If the fibre P supplies just one root and its whole subtree is unmarked with one leaf, then P itself is prime and the subtree is a single path. For a pure step p+1=2^b q with odd child q, ceil(p/2^i)=2^(b−i)q for 1≤i≤b. The terminal has q=1 and may be padded by ones. Composing ceiling halvings adds the shift exponents. Consequently every odd integer greater than one of the form ceil(P/2^s) must itself be an ordinary vertex on that path. The two forced ceilings above contradict this: such a vertex cannot be divisible by the absent prime 97, or by the excluded repeated prime 257. This proves that each fibre with just one leaf consumes a mark.

## Counting and the equality case

Put D=τ(m)−1. Each of the D fibres supplies at least one root and one descendant leaf. Distinct fibres have disjoint descendants by unique supply. If B_d denotes the number of leaves for fibre d, every fibre with B_d=1 takes a distinct mark, and each remaining fibre contributes at least one to Σ(B_d−1)=B−D. There are at most j−1 marks. Thus D≤j−1+B−D, proving the bound.

If B=D, then τ(m)≤j and each fibre consists of a single prime root and a path. For a prime l|m use the fibre (2^(8l)+1)/257. Its path has total charge C≤j−1. Multiplying its shift equations gives (1+2^(−8l))∏(1+1/q)=2^(S−8l)257^(C+1), where S is its total dyadic charge. The left side is between 1 and 4 by the geometric tail estimate for a path. Thus the right side lies in a finite set of rational numbers at fixed j. The bounded-mark path lemma bounds l in terms of j. Since every prime divisor is bounded and τ(m)≤j bounds every multiplicity, m and a are bounded. The case m=1 gives a=8.

The bounded-mark path lemma and its proof appear in BoundedMarkedPathLimit.md. This leaf-budget argument is a paper proof. VerifyCyclotomicTruncation.py independently checks the two integer ceiling formulas over any specified finite range. Positive leaf surplus and varying j remain open.
