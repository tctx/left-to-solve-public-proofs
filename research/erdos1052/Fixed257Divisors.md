# Bounded repeat exponent controls all multiplicities in the binary exponent

Suppose n is unitary perfect, 257 is its only repeated odd prime, its exponent e is even, and a=v₂(n) is 8 modulo 16. Write m=a/8. On these assumptions alone,
$$
 \tau(m)\le e .
$$
In particular the open task of bounding a for bounded e is equivalent to bounding the largest prime divisor of m for bounded e (with m=1 allowed). No specified simple prime, crossing index, allocation or bound on leaves is assumed.

**Supply.** Write P for the simple odd primes and V=1+257^e. The integer balance is
$$
 (2^a+1)V\prod_{p\in P}(p+1)=2^{a+1}257^e\prod_{p\in P}p .
$$
The existing Lean lemmas `exclude_seed_multiple` and `seed_valuation` in the [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/41778) give v₂₅₇(2^a+1)=1. Every other odd prime in the seed has multiplicity one by the balance. Also 3∤m: if m is an odd multiple of 3, then 97 divides 256^m+1 since 256³≡−1 modulo 97. Thus 97 is ordinary and its shift 98 supplies two copies of 7, impossible. All prime divisors of m are at least five.

The nontrivial divisors d of m index pairwise disjoint binary fibres rooted at the prime factors of Φ_(16d)(2). The d=1 factor is precisely 257. For d>1, put k=rad(d), X=256^(d/k), N=φ(k) and γ=Φ_(2k)(X)/X^N. Each root has as children all ordinary prime divisors of its shift. The balance supplies each child at most once. In each fibre multiplication cancels all children, giving its ordinary Euler mass
$$
 M=2^b(257/256)^C/\gamma
$$
for some integer b, where C is the sum of v₂₅₇(p+1) over that fibre. Every fibre has M>1. The product of the masses is less than two by the unitary perfect balance. Their total charge is at most e−1, since the seed itself consumes one copy of 257.

**Odd support.** If k has an odd number of prime factors and C=0, the cyclotomic product bounds imply 1+1/X−3/X⁵≤M<1+1/X. In particular the ordinary prime 3 cannot belong to this fibre: it would contribute 4/3>257/256. Nor can any prime p≡2 modulo 3 belong: since 3 divides its shift, 3 is an ordinary child in the same fibre. All its vertices are therefore 1 modulo 3, and greater than X. This supplies the exact residue condition within the fibre needed by the published [squarefree leaf argument](AllOddFibreCharge.md) and the [nonsquarefree grid argument](UnmarkedNonsquarefreeFibre.md). Both contradict C=0. The residue restriction outside this fibre is immaterial. The finite grid check has a separate [independent replay](IndependentFibreBitset.py).

**Even support and accounting.** For k with a positive even number of prime factors, 1<γ<1+1/X. If C=0 its mass exceeds 2/(1+1/X)>√2, so there is at most one uncharged fibre. If none is uncharged, e−1 covers the τ(m)−1 nontrivial divisors. Suppose one is uncharged. Every other fibre then has M<257/256. If m>1 choose d to be any prime divisor of m. For this odd-support fibre 256/257<γ<1, and C≥1. It cannot have C=1: if b≥0 its mass exceeds 257/256, and if b≤−1 it is smaller than (257/256)²/2<1. This fibre therefore pays at least two charges, covering the one uncharged exception. Again τ(m)≤e. The case m=1 follows from e≥2.

**Remaining question.** If the prime divisors of m are bounded by L≥2, then m≤L^Ω(m), where Ω counts primes with multiplicity. A chain of divisors obtained by successively adjoining each prime factor has length Ω(m)+1, giving Ω(m)≤τ(m)−1. Thus a≤8L^(e−1). Conversely bounding a bounds all the prime divisors. What remains at fixed e is whether a prime divisor of m can grow without bound. The divisor estimate is a paper proof with a reproduced finite computation; its full translation into Lean is pending.
