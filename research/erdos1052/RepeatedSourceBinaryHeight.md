# The repeated-source charge also bounds the binary exponent from below

For a unitary perfect n with sole repeated odd prime 257, put a=v₂(n), e=v₂₅₇(n), t=2^v₂(e). On the initial repeated-source fibre of (257^t+1)/2 write C for the sum of its ordinary 257-shift valuations, S for the sum of its ordinary binary shift valuations, and D=t−C. The exact forest identity and the joint mass exclusions give

    (1+257^(−t)) M = 2^(S+1)/257^D,      D ≥ 524289,

where M is the fibre Euler mass and M>1. Hence 2^(S+1)>257^D and S≥floor(log₂(257^D)). Independently, taking the binary valuation of the full unitary balance gives the sum of all ordinary binary shift valuations as a: the binary source is odd, and the repeated source 1+257^e contributes exactly one 2. Thus a≥S. The exact integer comparison

    (257**524289).bit_length() - 1 == 4197260

proves a≥4197260. The kernel-checked congruence a≡8 mod 16 then gives a≥4197272, or m=a/8≥524659. The two first odd opportunities are m=524659=113·4643 and m=524661=3·174887. Both are excluded by the prior certificate that every prime factor of m is at least 241. Therefore

    v₂(n) ≥ 4,197,304   and   v₂(n)/8 ≥ 524,663.

The calculation transfers a lower bound on the actual repeated-source index D and works for every odd multiplier e/t. The other global consequence of the same joint certificate is 4194304|e. These are necessary conditions. The kernel-checked part includes the original-predicate congruence; the joint interval exclusion is an exact computer-assisted proof. See JointCharge524288.md, RepeatedBaseDyadicGap.md and Universal257BinaryIndices.md for prerequisites and replay.
