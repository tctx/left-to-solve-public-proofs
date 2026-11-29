# The sole repeated odd exponent is divisible by 8,388,608

For a unitary-perfect n with sole repeated odd prime 257, the global finite charge exclusion now extends to every integer j from 1 through 4,194,304. Therefore

    8,388,608 divides v₂₅₇(n),   and   v₂(n) ≥ 33,578,392.

If v₂₅₇(n)=8,388,608, then v₂(n)/8 is prime. The uniform upper bound on this prime index is open.

## Mathematical transfer

The repeated-source divisor (257^t+1)/2 with t=2^v₂(e), e=v₂₅₇(n), yields an integer 1≤D≤t and ordinary complementary forests whose Euler masses lie within 2^−80 of R(D) and 2/R(D), where R(j) is 257^j normalized into [1,2). If D≤4194304 these are among the excluded intervals. Both dyadic endpoints are separated throughout the tested range by more than 2^−80. Hence D≥4194305 and the power of two t is at least 8388608.

The repeated fibre has ordinary binary budget S≤a=v₂(n) and 2^(S+1)>257^D. The exact integer (257**4194305).bit_length()−1 equals 33578031. The known congruence a≡8 mod 16 then gives a≥33578040 and odd m=a/8≥4197255. Testing the odd integers in [4197255,4197299) by division by odd integers below 241 excludes every one, since every prime divisor of m is at least 241. Thus m≥4197299 and a≥33578392.

Every prime-power divisor of m consumes at least 4194304 of the e−1 available ordinary shift charges, by PrimePowerFibreChargeTransfer.md with this extended exclusion. When e=8388608 this permits at most one prime factor of m, counting multiplicity. Since m>1, it must be prime. More generally the inequality is 4194305·W−2^(r−1)≤e−1, with W counting the odd-support divisors and r counting distinct prime factors of m. See OddSupportFibreBudget.md for the normalization argument.

## Exact replay

The range up to 524288 has the separate replay in JointCharge524288.md. For 524289 through 4194304 run

    python3 ContinueJointChargeReplay.py --lo 524289 --hi 4194304 --accelerated
    python3 RotationEndpointBounds.py --hi 4194304

The first command uses AcceleratedJointCharge.py and the same three audited outer tables. The coarse-to-fine cutoffs are 10^9, 10^13 and 10^16. The surviving counts were 643,9,0 on arm 3967; 2722,186,42 on arm 607/4111; and 2918,48,5 on arm 1783. AcceleratedJointCharge.py computes enclosures of normalized powers with outward-rounded fixed-point multiplication, falling back to exact integer exponentiation whenever its interval straddles the dyadic boundary. All comparisons at the outer-support stages use the same exact forest and infinite-tail estimates as in AllLeafJointExclusion.md.

For the 42 survivors on arm 607/4111 use RefineFastJointResiduals.py with the complete list printed by the third scan stage (the final line of wide-joint-4111-524289-4194304-3.log). It uses FastExpandedJointCascade.py and FixedPointRotation.py. It keeps all placements and widens the candidate-generation cap by the target radius. Every one of the 42 closes. For the other five run

    python3 DeepAnySupportArm.py 1783 950085 1800891 2724441 3448107 4166778

This starts with exhaustive finite-prefix states from AuditDeepJointCharge.py at 10^13. For each viable placement it intersects mandatory labels and unions potentially admissible labels across all residual states. ConditionalJointForest.py then regenerates the possible large labels and applies the conservative infinite tail bound. All five close by 10^19. Files wide-joint-4194304-summary.log, joint-deep-4194304-summary.log and deep-1783-4194304.log record these results. The finite window exclusions are exact computations outside Lean. The original-predicate Lean transfer for the earlier valuation-ten subcase is in RepeatedBaseJoint.lean.
