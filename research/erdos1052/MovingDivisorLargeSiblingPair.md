# Every moving binary divisor forces a pair of large ordinary siblings

Fix an upper bound on e and a threshold K on the sole-repeated-257 branch. For all sufficiently large positive binary divisor labels d∣m, one of the following holds in the canonical fibre of Φ_{2d}(256).

* Two distinct ordinary prime factors of the seed exceed K.
* Some ordinary vertex p has two distinct ordinary prime children q and r, both exceeding K. In particular qr divides p+1.

There is no bound assumed on the number of roots, leaves, branching vertices or ordinary primes. In the prime-seed case the second conclusion is compulsory. The proof gives a qualitative uniform threshold depending on e and K. It does not locate the first branching vertex.

Suppose the assertion fails for unbounded d at fixed charge. If there is an ordinary root above K it is unique. Since an ordinary child is strictly smaller than its parent, no vertex above K can occur underneath a smaller vertex. Follow this unique large root and repeatedly follow the unique child above K whenever one exists. Complete the resulting path to any leaf. If no root is large, take any root-to-leaf path. Every omitted root and every immediate off-path child is now at most K.

These omitted labels are distinct ordinary primes. A shared child would violate uniqueness of ordinary supply, and a seed root cannot also be supplied by a shift in the same fibre. Therefore their product divides K!, regardless of the width of the forest. This contradicts the uniform side-product growth in [MovingDivisorSideProduct.md](MovingDivisorSideProduct.md).

Equivalently the largest possible value of the smaller member of a sibling pair, allowing two seed roots as siblings, tends to infinity. This deduction is a paper proof and uses the earlier unary and divisor-count results identified in the linked argument.
