# The initial repeated-source fibre excludes dyadic valuation ten

Let 257 be the only repeated odd prime, e=v₂₅₇(n), t=2^v₂(e), and u=e/t, so u is odd. We know t≥1024 and a=v₂(n)≥1928 on this branch. The argument only needs a moderately large a and explicitly uses no upper bound on u.

Since 257≡1 modulo four, F=(257ᵗ+1)/2 is odd. It is coprime to 257, greater than one, and divides 1+257ᵉ: (257ᵗ+1) divides (257ᵗ)ᵘ+1 since u is odd. Every prime dividing F is an ordinary prime, since it appears on the supply side of the balance and is neither 2 nor 257. It occurs there to exponent exactly one because each ordinary prime has exponent one on the demand side. Thus F is a squarefree product of distinct ordinary roots.

Write P₀ for all ordinary descendants of these roots, P₁ for the remaining ordinary vertices, and M₀,M₁ for their Euler products. Both sides are closed. If a vertex outside P₀ supplied a vertex in P₀, that child would already be supplied by F or by an ordinary parent in P₀. Either possibility violates unique supply. This proves closure of the complement even though the repeated source can have additional factors outside F.

Factor cancellation, with S and C the sums of v₂(p+1) and v₂₅₇(p+1) over p∈P₀, gives

    (1+257^(−t)) M₀ = 2^(S+1) / 257^(t−C).

To interpret the displayed quotient initially as a positive rational allow a signed integer exponent. The nonempty root set gives S≥1, and M₀≤2. If C≥t the right-hand side is at least four whereas the left-hand side is less than four. Hence D=t−C is an integer with 1≤D≤t.

Assume t≤65536 and set R=257ᴰ/2^floor(log₂257ᴰ). The exact scalar replay below puts R between 1+2^−80 and 2−2^−80 throughout the tested range. The left side is greater than one and at most 2(1+257^−t), while any dyadic normalization of the right side is an integral power of two times 2/R. The normalization must be 2/R: the next smaller choice is <1; the next larger is at least 4/(2−2^−80)>2+2^−80, exceeding the left side. Hence

    M₀ = (2/R)/(1+257^(−t)),
    M₁ = R(1+257^(−t))/((1+2^(−a))(1+257^(−e))).

These masses are within 2^−80 of 2/R and R respectively. The ordinary closed forests meet exactly the same joint target and support constraints as in AllLeafJointExclusion.md with their sides exchanged. The prefix check never restricts which groups belong to the first side. Apply the 65536 certificate to D to contradict t≤65536. In particular 131072 divides e.

For the more immediate valuation-ten exclusion only D=1,…,1024 is needed. The independent 8193 certificate includes this entire range and both scalar endpoints can be checked directly. As the verified Fixed257OrderGaps.exponent_split gives either v₂(e)=10 or 524288∣e, the conclusion is

    524288 ∣ v₂₅₇(n).

The same implication holds if one only uses the independently checked 1024 range, without the extended 65536 computation. The divisibility conclusion is a composition of the numerical joint certificate and the verified exponent split; the finite joint exclusion itself is currently an exact integer replay.

To check both endpoint margins, start z=1 and for j from 1 to the desired bound replace z by 257z. Set N=2^floor(log₂z); integer comparisons z·2^80>(2^80+1)N and z·2^80<(2^81−1)N check both margins.
