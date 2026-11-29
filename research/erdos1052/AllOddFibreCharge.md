# Every odd-support fibre requires a mark on the 257 branch

Under the hypotheses of [the odd-support nonsquarefree fibre result](UnmarkedNonsquarefreeFibre.md), let a=8m and let J=j−1 be the total 257-adic charge in the binary forest. Then the total number τ(m) of positive divisors satisfies
$$
 \tau(m)\le J+2=j+1.
$$
This holds without a bound on the number of leaves. The step for nonsquarefree odd-support fibres uses the finite grid certificate. Here is the remaining squarefree case.

Suppose d>1 is squarefree with an odd number of prime factors, and its fibre is unmarked. Now X=256, and the same cyclotomic estimate as in the linked proof gives the ordinary Euler product M between 1+1/X−3/X^5 and 1+1/X (strict upper endpoint). Every vertex q>X, hence is 1 modulo 3 under the branch restrictions. Each terminal leaf is q=2^s X−1 with s positive and odd. The choice s=1 gives 511=7·73, impossible. Each odd s≥3 contributes at most one leaf. Cover the forest by all paths upwards from those leaves. Every parent y of x satisfies y−1≥2(x−1). The sum of reciprocals over the entire forest is thus at most
$$
 A\le\sum_{s\ge3,\,s\text{ odd}}2/(2^sX-2)
 \le \frac{1}{X-1}\sum_{s\ge3,\,s\text{ odd}}2^{1-s}
 =1/(3(X-1)).
$$
Overlaps enlarge this upper bound. Consequently M≤1/(1−A)≤765/764, strictly below 1+1/256−3/256^5. This excludes the fibre.

Thus all nontrivial odd-support divisors cost a mark. At most one nontrivial even-support fibre is unmarked, since each would have Euler product above √2. All fibres are disjoint, so τ(m)−2≤J. This bounds multiplicities and the number of primes dividing m; it leaves their sizes open. The combinatorial argument is on paper. The 20-bit obstruction was independently replayed by [bitset convolution](IndependentFibreBitset.py).
