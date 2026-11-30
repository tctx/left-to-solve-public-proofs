# Root-dependent Euler bounds at the physical cutoff

Let T ≥ 2, let P denote the ordinary simple odd primes in a squarefree repeat-257 balance, and use a descendant-closed part of P. In the large forest (p > T), follow the largest ordinary child whenever it is large. Each resulting path anchored at p contributes at most B(p) = (p+1)/(p−1). A boundary anchor with ordinary children has all of them at most T. Each such child is eligible because unique supply prevents another small parent. The complete child sets of distinct anchors are disjoint. Smooth anchors use the separate smooth-leaf cap.

For each eligible q choose a lower bound L(q), initially T+1. To certify a larger value verify both of these conditions.

* L(q) ≤ 2q²−1.
* Each integer p = 2^k 257^j q − 1 with k ≥ 1, j ≥ 0, and T < p < L(q) has an explicitly verified proper divisor.

Charge each nonsmooth anchor to its smallest ordinary child q. If it has another child r, then r > q and 2qr divides p+1, because 2, q and r are pairwise coprime. Thus p ≥ 2q²−1. In the singleton case q has valuation one in p+1. Indeed p+1 is a factor on the left of the balance, whereas q has valuation exactly one on the right, where q is ordinary, simple, odd and different from 257. Closure of the ordinary primes shows that the remaining prime factors are 2 and 257. Therefore p+1 = 2^k 257^j q with k ≥ 1, and the proper-divisor check implies p ≥ L(q). In both cases B(p) ≤ B(L(q)). The disjoint child sets allow an upper bound by the product of B(L(q)) over all eligible q. The default T+1 follows directly from p > T without the square-size condition.

For a search state with possible set Q and forced set K, replace the small Euler product by the product of (q+1)/q over Q. Eligible labels are contained in the subset of Q with q ∤ r+1 for every r in K. All weights are ≥ 1, so enlarging the eligible set preserves the bound.

## Two shallow replays

At T = 10¹³ the search states of 78904 require six nondefault weights and 56 divisor witnesses. For 325146 the numbers are twelve and 119. With the stated smooth cap from the 2⁸⁰ outer cut, exact rational comparison verifies ten and two weighted low terminals respectively. All other low terminals in the projected Python replays passed the existing coarse bound. The five direct conflict pairs among the added masks share 4327139911, 991 or 33548287. The remaining indirect conflict uses 1064076054583 → 133009506823 and then the common supplier target 991. Added self-membership bits follow by equality.

The JSON packets record the terminal states, smooth cap, added mask bits, nondefault lower bounds and divisors. The standalone checker enumerates every relevant (k,j) and multiplies exact fractions. The independent generator also reproduces every listed bound and witness.

```
python3 K19CheckMergeWeights.py K19MergeWeight78904.json K19MergeWeight325146.json
python3 K19RegenerateMergeWeights.py K19MergeWeight78904.json K19MergeWeight325146.json
```

The numerical certificates assume the stated search-state projection, cutoff coverage, smooth cap and propagation. These checks alone do not constitute a Lean proof of either indexed case.
