# A charge cost for every prime-power divisor of the binary index

Let n be unitary perfect with sole repeated odd prime 257. Put a=v₂(n), e=v₂₅₇(n), and m=a/8. In the fixed-257 inventory, a≡8 mod 16, e is even, m>1, and each prime divisor of m is at least 241. The prior canonical fibre construction assigns a disjoint ordinary descendant set to each nontrivial d|m. Write C_d for the sum of v₂₅₇(p+1) over that set. All these charges together are at most e−1. The independently replayed joint charge exclusion in AuditAllLeafJointCharges.py applies to the following prime-power divisors simultaneously:

* C_p ≥ 8193 for every prime p|m.
* C_(p^k) ≥ 8194 whenever k≥2 and p^k|m.

Consequently, with Ω(m) counting prime factors with multiplicity and ω(m) counting distinct primes,

    e−1 ≥ 8194 Ω(m) − ω(m) ≥ 8193 Ω(m).

In particular e≥8194, and combining this with the kernel-checked exponent dichotomy yields e≥11264. When e≤16386, Ω(m)=1 and m itself must be prime. This is a finite arithmetic certificate combined with proved fibre identities. The interval exclusion has an independent Python replay and has not been translated into Lean.

## Why the same interval exclusion applies

For d=p^k, put u=p^(k−1), and write X=256. The cyclotomic factor F is (X^(pu)+1)/(X^u+1). Its normalized value relative to 2^(8(p−1)u) is

    γ = (1+X^(−pu))/(1+X^(−u)).

Cancelling edges inside the ordinary forest gives its mass M=∏(q+1)/q as a power of 2 times 257^C_d divided by γ. If k=1 the term 1+X^−1=257/256 shifts the 257 exponent to j=C_d+1. If k≥2 then u≥241 and j=C_d. In the latter case C_d>0 follows from the negative radical Möbius sign, by Fixed257ActualDivisorCount.odd_pays. This positivity is needed to apply the finite scan, which begins at j=1.

Define R=257^j/2^floor(log₂(257^j)). Up to a dyadic multiplier the ratio M/R is 1/(1+X^(−p)) in the first case and (1+X^(−u))/(1+X^(−pu)) in the second. It differs from 1 by at most 2^−1928 in both cases. For every tested 1≤j≤8193 the distance of R from both 1 and 2 exceeds 2^−80, by direct integer comparison (PrimePowerChargeTransfer.py). Therefore the dyadic multiplier is 1 since the actual ordinary fibre mass lies in (1,2).

The ordinary complement has mass M'=2/((1+2^−a)(1+257^−e)M), directly by unitary perfection. Since a≥1928 and e≥1024, we get |M−R|<2^−80 and |M'−2/R|<2^−80. The joint certificate excludes precisely these simultaneous intervals on all three permitted support branches for each 1≤j≤8193. Its closure and unique-supply tests concern the two ordinary forests and do not depend on the choice k=1. In particular, distinct cyclotomic labels yield disjoint ordinary closures and the full complement of any one of them is closed under ordinary factors of shifts. This proves both individual bounds, and summing over the distinct prime-power labels proves the cost inequality.

Public antecedents: the exact unitary-perfect balance, disjoint canonical fibres, their 257 charge inequality, and odd_pays are recorded in the checked divisor-count submission at https://github.com/lefttosolve2/open-math-agents/pull/72340. The three outer support lists used for the independent arithmetic replay are documented in Universal257SourceFloors.md. The exponent dichotomy is in Official257ExponentSplit.lean. These bounds concern only the sole-repeated-257 branch.
