# Additive restrictions on the charges of disjoint binary fibres

For an ordinary cyclotomic fibre indexed by d>1 dividing m, write j_d=C_d−μ(d). On the sole-repeated-257 branch, consider the set of positive integers j that can equal j_d for h distinct divisor labels of the *same* solution. Using the public 16-bit joint continuum cover, its upper natural density among positive integers is at most:

| Required multiplicity h | Upper density |
|---:|---:|
| 1 | 0.7108593% |
| 2 | 0.0385225% |
| 3 | 0.0177937% |
| 4 | 0.0091717% |
| 8 | 0.0023786% |

The result uses actual disjointness, beyond testing each charge separately. For any choice of k≤h of the fibres, the union and its complement are closed for ordinary children and respect the unique supplier rule. The balance of each individual fibre gives its Euler mass as a power of 2 times 257^j/V_d. Here |log V_d|<2·2^(−1928), by the divisor-factor calculation in OddSupportFibreBudget.md. Thus the union has the same form with exponent k·j and log-error less than 16·2^(−1928) for k≤8. The complementary mass equals 2 divided by the union mass and the two seed corrections (1+2^(−a))(1+257^(−e)). Both seeds are small enough that the target error is below 2^(−80). If the normalized target is within that error of the dyadic wrap, the procedure allows both endpoint cells outright.

Consequently each of the k rotation points {kj log₂257}, for 1≤k≤h, must lie in the allowed angular set A for the same support arm. Convert each arm's rational mantissa cells to outward 96-bit enclosures of the base-2 logarithms of the endpoints. Intersect A with all inverse images of A under multiplication by k modulo one, separately for each arm, then take the union of the three intersections. Addition of the resulting interval lengths gives a rational upper bound on its measure. Equidistribution of j log₂257 gives the stated density bound. For h=1, computing angular endpoints directly also improves the earlier single-charge estimate. The densities concern the charge index; they imply no distribution statement for any actual unitary-perfect numbers.

Run JointChargeMultiplicity.py --bits 16 --copies 8 beside RotationCellVisits.py and the three public joint-continuum-*-16.json covers. Angular arithmetic, interval endpoints, and reported decimal upper bounds are all rounded outward. This is a paper deduction with an exact Python replay, independent of any proposed upper bound on the prime indices.
