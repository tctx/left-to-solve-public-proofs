# A charge floor for every binary prime-index fibre, without a width bound

Suppose 257 is the sole repeated odd prime. Write a=v₂(n)=8u and e=v₂₅₇(n). The support and prime-index results give e≥1024 and ℓ≥241 for every prime ℓ dividing u>1. For F=(256^ℓ+1)/257 take its canonical ordinary descendant fibre. Let C be the total 257-valuation of its ordinary shifts and put j=C+1. Every such fibre has **j>8193**. A Python integer certificate independently reproduces the exclusion using three public ordinary-prime tables. An extended exact two-pass proof described below gives j>65536.

**Two closed forests.** Write M₀ for the Euler product ∏(p+1)/p on the fibre and M₁ for the product over all ordinary vertices outside it. The ordinary descendant relation respects this partition: a child of a fibre vertex is in the fibre, and a child in the fibre cannot also be supplied from outside because the ordinary supply is unique, including the root supply from the seed. The same argument forces every globally mandatory child, parent and ancestors along their occupied ordinary edges onto the same side. These give the groups

| Global support arm | Groups, allocated independently to either side |
|---|---|
| 3967 | {3,5,19,607}, {7,223}, {31,3967} |
| 4111, 607 | {3,5,19,607}, {7,223}, {31}, {4111} |
| 1783 | {3,5,19}, {7,223,1783}, {31,991}, {4111} |

Each actual arm's sorted ordinary list through 10¹⁶ is bounded above by its corresponding table. The lists and independent integer audits are in AuditSplitRootFloors.py and Audit1783SourceFloors.py. The support classification is [PR 54167](https://github.com/lefttosolve2/open-math-agents/pull/54167). The index lower bound and its factor certificates are in Universal257BinaryIndices.md.

**Target windows.** Set R=257ʲ/2^floor(log₂257ʲ) and X=256^ℓ. The canonical cancellation gives (1+1/X)M₀=2^hR. Since M₀≤2 and X≥2^1928, there is no wrap at the dyadic boundary when R>1+2^−80; the replay tests this exactly for every j it claims. Also (1+1/X)M₀>1, so h=0. The full Euler balance gives

    M₀ = R/(1+1/X),
    M₁ = (2/R)(1+1/X)/((1+2^(−a))(1+257^(−e))).

Using a≥1928, e≥1024 and ℓ≥241, both M₀ and M₁ are within 2^−80 of R and 2/R respectively. The computed targets use outward dyadic rounding throughout.

**Upper envelope at a finite cutoff T.** In either side, associate each nonterminal vertex to its *smallest* ordinary child. The retained edges form disjoint paths because no child has two suppliers. A path ending below at p has Euler mass at most B(p)=(p+1)/(p−1), by the inequality (1+1/p)B(q)≤B(p) when q≥2p−1. When the lower endpoint is a known small label, compute its maximum possible continuation backwards through the remaining small-label pool, allowing next labels above T to contribute B(T). At a vertex with a known owner the continuation is forced to that owner if the vertex is its smallest child, and ends otherwise. Multiply the path ceilings for all possible smooth leaves in the pool. This overcounts mutually incompatible paths and therefore remains an upper bound.

A path with bottom q>T has q+1=2ᵇ257ᶜ where b≥1,c≥0. For the n values of c with 2·257ᶜ≤T+1, the sum of 1/(q+1) for each dyadic tail is at most 2/(T+1). For all higher c, summation gives at most 257/(256·257ⁿ)<(514/256)/(T+1). Since 2/(q−1)≤2(T+1)/((T−1)(q+1)), the sum of B(q)−1 is at most (4n+5)/(T−1). Thus the unbounded product of all such ceilings is bounded by (T−1)/(T−1−4n−5). The independent auditor uses this coarse uniform formula without any bound on width, charge, prime index or height. The primary scanner uses a sharper sieved smooth tail.

**Exhaustive placement.** Enumerate all side allocations of the mandatory groups. In each search node a prime may be on side zero, on side one, or absent. Assigning a prime forces all its children on the same side, excludes all alternative consumers of those children, and removes all descendants relying on excluded vertices. Reject a node if a side's known mass exceeds the target upper bound or its path envelope falls below the target lower bound. For an undecided prime p one can prune its whole dependent set from a side if even the known mass times (1+1/p) would overshoot. A node still open at the depth cutoff counts as unresolved. Rerun every unresolved index at greater T and depth. Rejections therefore include all possible large-prime extensions.

**Replaying the 8193 certificate.** In one directory put AuditAllLeafJointCharges.py and the three tables split3967-1e16.txt, split4111-1e16.txt and present1783-1e16.txt. Run

    python3 AuditAllLeafJointCharges.py --hi 8193

This exact independent checker uses no cached windows and separately encloses every normalized power. The cutoff stages are 10⁸,10¹¹,10¹³,10¹⁶. The remaining-index counts are 6,0 on arm 3967; 19,3,1,0 on arm 4111; and 19,2,0 on arm 1783. The singleton j=2169 at the third 4111 stage is eliminated at the fourth. All three final residual lists are empty. Alternative scanner AllLeafJointCharges.py independently closes all three by 10¹³ with 80-bit upward-rounded upper envelopes and a sharper tail.

**Budget consequence.** The global shift valuation is e−1, because the binary source supplies exactly one 257 and the repeated source supplies none. Consequently j=C+1≤e for each fibre, by the singleton case of Fixed257CanonicalFibre.family_charge. There exists at least one such ℓ since u>1. No equality between the fibre charge and the ambient exponent is assumed.

**Extended replay through 65536.** Run AllLeafJointCharges.py on each case with --lo 1 --hi 65536 --limit 1000000000 --depth 20. Rerun each reported list with --indices and --limit 10000000000000 --depth 48. The only residuals are j=52670 and 58450 on the 4111 arm. Rerun those two at --limit 10000000000000000 --depth 65, leaving only j=52670. On that 607-present arm invoke the previously published AllocationCascadeBatch.py at --indices 52670 --limit 10000000000000 --depth 35 --radius 1/1208925819614629174706176 --out carry.json. Rerun at --limit 100000000000000000 --depth 55 with the same index, radius and --carry carry.json. The second scan uses 91 possible labels in its enlarged conditional inventory and closes the last possibility in nine nodes. This stronger cutoff permits j>65536, hence e>65536 on the sole-repeated-257 branch and e≥66560 with the exponent multiple of 1024. These are lower bounds on possible exponents.
