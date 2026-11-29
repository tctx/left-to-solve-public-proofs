# A quantitative bound from siblings along one descending path

Assume the actual squarefree ordinary prime forest for the prime-index binary fibre F=(2^(8ℓ)+1)/257. Take any descending path p₀,...,p_m from one ordinary root to a leaf; append p_(m+1)=1. All ordinary siblings off the path, including the other top roots, form a set S of distinct odd primes. Let c_i=v₂₅₇(p_i+1) and set

    L = 257^(1+Σ_i c_i) ∏_(r∈S) r .

Then 8ℓ≤3L². No condition is imposed on what happens below a sibling. In particular, if the largest child is selected each time, K is the largest discarded child and e bounds all 257 charges, one can use L≤257^(1+e)∏_(3≤p≤K, p prime, p≠257)p. An unbounded prime index at fixed e requires K≥(1/2−o(1))log ℓ by the prime number theorem. The claim is conditional on the existing fibre identities and does not establish an upper bound on K.

Put M₀=257 times the product of the other top roots, N₀=8ℓ, and D₀=1. Then M₀p₀=2^N₀+D₀. At a path vertex write p+1=2^b A q, where A is 257^c times the product of its discarded children and q is the selected child, or 1 for a leaf. Always b≥1 and A is odd. If N>2L and Mp=2^N+D with D odd, 1≤D≤M≤L, then b<N and 2^b is the precise two-part of D+M: indeed 2^N>D+M. Hence D'=(D+M)/2^b is a positive odd integer at most M, and we have

    M'=MA,     N'=N−b,     M'q=2^N'+D',     b≤log₂(2M)≤M.

The denominators are nondecreasing, with last value at most L. In the high region N>2L all represented primes p exceed 2M since 2^N>2L². The artificial terminal 1 is impossible there; stop upon reaching N≤2L.

Fix one constant denominator M across consecutive high vertices. Set C(h)=⌊2^h/M⌋+1. Since M>1 is odd, Mp=2^N+D with 1≤D≤M implies p=C(N). At any height between consecutive vertices, write h=N_child+j=N_parent−k with k≥1. The relation p_parent+1=2^(j+k)p_child gives C(h)=2^j p_child. For instance divide ⌊2^N_parent/M⌋=p_parent−1 by 2^k; the quotient is 2^j p_child−1. Thus on the entire closed interval between the bottom and top high vertices, each C(h) is a power of two times a prime greater than 2M.

For every M>1 odd there is a recurring odd prime q≤2M dividing C(h) at least once in every 2M² consecutive integer heights. To see this put h₀=ceil(log₂(M²)) and X=2^h₀. Then M²≤X<2M² and M<C(h₀)≤2M. If C(h₀)=2^j, then C(h₀)≤X implies 2^j|X, while 0<M C(h₀)−X≤M<2^j. This is impossible. Take any odd prime q|C(h₀). The parity of Mq permits Euler's theorem: 2^h mod Mq depends only on h mod φ(Mq), even when q|M. From the remainder modulo Mq one recovers ⌊2^h/M⌋ modulo q, so every h≡h₀ mod φ(Mq) has q|C(h), and φ(Mq)≤Mq≤2M². Such an h is impossible inside the high constant-denominator block.

Consequently each high block spans <2M² in its interior, and departing from its last vertex costs at most M. Distinct block denominators grow by odd integral factors ≥3. Their reciprocal geometric sums give ΣM²≤9L²/8 and ΣM≤3L/2. Including the terminal low height proves

    8ℓ ≤ 2L + Σ(2M²+M) ≤ 9L²/4 + 7L/2 ≤ 3L²

since L≥257. All local 257 charges and all actual sibling labels need only be counted once. If desired, the off-path product itself is bounded below by √(8ℓ/3)/257^(1+Σcᵢ), on every descending path.

Under a uniform bound on ℓ, the entire finite fibre and every sibling label are bounded by 2^(8ℓ)+1. Conversely the inequality proves that bounded K for one greedily descending path in each fibre at bounded e suffices for bounded ℓ. The high-segment proof uses only arithmetic and primality; its Lean version is CeilingUnaryBlock.lean.
