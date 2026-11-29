# A path with bounded total 257 charge and a fixed rational target

Fix a positive rational T and a nonnegative integer J. Consider finite
strictly increasing paths of odd primes p₀,…,pₖ such that

    pᵢ₊₁ + 1 = 2^bᵢ · 257^cᵢ · pᵢ,  bᵢ ≥ 1, cᵢ ≥ 0,  Σcᵢ ≤ J.

If (1+2^(−L)) ∏ᵢ (1+1/pᵢ) = T, then L is bounded in terms of T and J.
The same conclusion holds when T ranges over a fixed finite set.

**Uniform tail estimate.** On any suffix starting with prime q, its ith
vertex is at least 2^i(q−1)+1. Multiplying the Euler factors for those
lower bounds telescopes. Every finite suffix product lies between 1 and
(q+1)/(q−1), independently of its length or marks.

**Extraction.** Choose solutions with strictly increasing L for a fixed T.
Then T>1. If the least prime tends to infinity along a subsequence, the
tail estimate gives T=1. Some fixed least prime therefore occurs along
an infinite subsequence with unbounded L. Repeat after any fixed prefix
of Euler product P. Infinitely many paths ending at that prefix cannot
have unbounded L, since their equation reads T=P(1+2^(−L)). If the
next primes on all remaining paths escape to infinity, the same tail
estimate gives T=P. This contradicts the strict inequality T>P for
every finite solution containing that prefix. Thus there is a next
prime which occurs infinitely often with unbounded L. Repeating gives
an infinite prime path. For each chosen prefix, letting L tend to
infinity along its subsequence bounds T/P between 1 and the tail bound
starting at the smallest possible next prime, 2pₖ−1. This upper bound
tends to 1 down the path, so its infinite Euler product equals T.

Every finite prefix uses total charge at most J. The exponents bᵢ,cᵢ
are determined by consecutive vertices, so at most J links in the
infinite path are marked. After the last marked link the remaining
Euler product is rational, as the quotient of T by a fixed rational
prefix product.

**The unmarked infinite path.** Relabel its first prime u₀, and put
s₀=0, sᵢ=b₀+⋯+bᵢ₋₁ for i≥1. Then
uᵢ/2^sᵢ=u₀−Σ_{t=1}^i 2^(−sₜ), and the product through uᵢ is
2^sᵢ(u₀+1)/uᵢ. Rationality of the limiting product makes
θ=Σ_{t≥1}2^(−sₜ) rational. Its indicated binary expansion is
eventually periodic, including the all-ones alternative for dyadic
rationals. There are infinitely many ones. Consequently the gaps
bᵢ between consecutive ones are eventually periodic. In the periodic
part, the transition over one full period is an integral affine map
x ↦ 2^d x − h with d≥1. It permutes the residue classes modulo the odd
prime u at the start of that period. Some positive iterate returns to
zero modulo u. The corresponding path vertex exceeds u and is divisible
by u, contradicting primality.

**Application to the two-leaf binary component.** Write a=8m with m odd
and assume 2^a+1 squarefree, divisible by 257 exactly once. Its distinct
cyclotomic factors Φ_(16·d)(2) for d|m are >1. Each d>1 therefore supplies a
different ordinary root; different roots have disjoint descendants by
unique supply. With at most two leaves, composite m must be ℓ² for a
prime ℓ. Both noninitial fibres are then prime, and each root subtree is
a single path (possibly marked). For p=(2^(8ℓ)+1)/257, multiplying the
shift equations on its subtree, including the terminal shift, gives
∏β=2^S 257^C/p where C≤j−1. Hence

    (1+2^(−8ℓ))∏β = 2^(S−8ℓ)257^(C+1).

The left side is >1 and ≤4 by the tail bound. At fixed j the right side
ranges over finitely many rationals. Apply the marked-path theorem with
L=8ℓ and J=j−1. Thus a is bounded on this composite-m, at-most-two-leaf
slice for every fixed j. Prime m and unbounded j remain open.

This is a paper proof. The finite path identities and the hypotheses of
the component decomposition are explicit. The limiting argument has not
been checked in Lean.
