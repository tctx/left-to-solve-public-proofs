# A 2²² divisibility condition for the repeated exponent

If 257 is the sole repeated odd prime in a unitary-perfect integer n, then

    4,194,304 divides e = v₂₅₇(n).

This is a computer-assisted deduction. The order exclusions at valuations 20 and 21 have Lean proofs in Official257ExponentSplit.lean. The finite joint mass exclusion below uses exact outward-rounded rational and integer arithmetic.

Write t=2^v₂(e). The repeated-source divisor (257^t+1)/2 and its ordinary complement give the two normalized mass windows from RepeatedBaseDyadicGap.md with reversed sides, for an integer D satisfying 1≤D≤t. All three possible ordinary support inventories are covered. For every j=1,…,524288 the two windows about the normalized power R(j) and 2/R(j) are incompatible with those inventories. RotationEndpointBounds.py checks both dyadic endpoint margins for this entire range. Taking j=D forces t>524288. The independently Lean-checked high_layers theorem excludes t=2^20 and t=2^21. The next available power is 2^22. This deduction does not bound the binary prime indices from above.

## Reproduction

For the range 1 through 65536 use the uncached AuditAllLeafJointCharges.py with --hi 65536 and then AuditDeepJointCharge.py for its one remaining index 52670. Both replay logs are public. The interval bounds and ordinary-prime tables are described in AllLeafJointExclusion.md. For the higher range run the following from the same directory as AllLeafJointCharges.py and the three ordinary prime tables.

    python3 WideJointChargeReplay.py --lo 65537 --hi 524288
    python3 RefineJointResiduals.py 52670 420656 442694 479505 481674 505099
    python3 RotationEndpointBounds.py --hi 524288

The second command uses ExpandedJointCascade.py. The progression of unresolved counts at cutoffs 10^9, 10^13, and 10^16 is 74,2,0 on the 3967 arm; 334,26,5 on the 607/4111 arm; and 342,7,0 on the 1783 arm. Each of the five remaining indices is excluded on the 607 arm by a further exact search through 10^17 or 10^19, including an analytic bound on the infinite tail. Logs are wide-joint-524288-summary.log and joint-deep-expanded-summary.log. The deep search keeps every surviving placement separately, and includes the 2^−80 window radius when estimating conditional candidate masses as well as in the final endpoint tests.

**Replay correction for the earlier extended range.** In the original AllocationCascadeBatch.py, the optional positive-radius final comparison used wider endpoints than the conditional candidate generator. For positive-radius checks use ExpandedJointCascade.py. It includes the radius in both places. It again closes the earlier index 52670 by 10^17. The separate uncached AuditDeepJointCharge.py implementation for that index does not use the narrow conditional filter and also closes it.

The same exclusion gives 524289 W − 2^(r−1) ≤ e−1, in the notation of OddSupportFibreBudget.md. In particular Ω(v₂(n)/8)≤(e−1)/524288. At the first unexcluded exponent e=4194304 this leaves at most 20 divisors of v₂(n)/8. No assertion of existence is made at this exponent.
