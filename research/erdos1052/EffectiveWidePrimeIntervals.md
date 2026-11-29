# A computable interval that must contain a wide prime

For every fixed odd powerful core K and every integer Y≥2, one can explicitly compute t=t(K,Y) such that every unitary perfect number of that core with binary exponent a≥t has an ordinary prime p≡3 modulo 4 in (Y,2^t]. In particular one can precompute arbitrarily many disjoint compulsory intervals for sufficiently large a. This quantifies the persistence conclusion of [the shell estimate](FixedCoreEulerLimit.md).

Let M=floor(log₂ K), E=2(M+Y), U₀=2. For i=0,…,E−1 set
$$
 B_i=\max(3,Y,2K(U_i!)),\qquad U_{i+1}=1+B_i2^{B_i}.
$$
Write F=U_E. Choose t≥1 with 2^t≥Y and
$$
 2^t> 2K(F!)(2M+2t+5).
$$
Such t is found by finite search, since the exponential dominates the linear term. These bounds are deliberately coarse.

**Finite forest below a cutoff.** Truncate the ordinary prime set at any Z≥Y and assume that all its wide primes are ≤Y. The truncation is downward closed: every ordinary child of p divides (p+1)/2 and is smaller than p. A vertex is exceptional if it is wide, marked (its shift meets K), or branching (at least two distinct ordinary children). Every leaf is wide or marked. There are at most M marked vertices and Y wide vertices, hence at most M+Y leaves. The number of branching vertices in a finite forest is at most its leaf count. There are thus at most E exceptional vertices.

Order exceptional vertices by increasing prime. Every other vertex has one child q with p+1=2q, because it is narrow, unmarked, and each ordinary prime occurs in a shift with multiplicity at most one. Since descending eventually reaches a leaf, all vertices lie on a string of such steps lying above some exceptional vertex, including a string of length zero. Assign each vertex to the first exceptional vertex reached on descent, stopping immediately at an exceptional vertex.

After processing i exceptional vertices, every vertex assigned to them is ≤U_i. This holds vacuously for i=0. For the next exceptional b, every child belongs to an earlier class and is ≤U_i. If b is wide then b≤Y. Otherwise b+1 equals twice the product of its ordinary children times an odd divisor of K. The children are distinct, so their product divides U_i!, and b≤2K(U_i!). Thus b≤B_i in either case. In the string above b, the h-th label is 1+2^h(b−1). At h=b−1 it would be composite by Fermat's little theorem modulo b. Therefore each vertex assigned to b is at most U_{i+1}. The sequence U_i increases, which completes the induction and bounds every vertex of the truncation by F.

**Rational gap.** Suppose there is no wide prime in (Y,2^t] and let T be all ordinary primes ≤2^t. Its product D divides F! by the forest bound. Write V=σ*(K) and H=∏_{p∈T}(1+1/p). The exact balance implies H<2K/V because 1+2^(−a)>1. Consequently
$$
 1-\frac{VH}{2K}
 =\frac{2KD-V\prod_{p\in T}(p+1)}{2KD}
 \ge \frac1{2K(F!)}.
$$
The logarithmic gap log((2K/V)/H) is at least this large by −log x≥1−x. But the same gap is the logarithm of the binary factor plus the prime tail above 2^t. For a≥t the uniform shell estimate bounds it by (2M+2t+5)/2^t, strictly below 1/(2K(F!)). This contradiction proves the claim.

This gives an effective restriction on any unbounded sequence of candidates. Ruling out all such sequences still requires another obstruction. The argument here is on paper.
