# Separating prime and composite binary quotients

Let $n$ be unitary perfect, let 257 be its only repeated odd prime, and write $a=v_2(n)=8m$ with $m$ odd. Assume $e=v_{257}(n)$ is even. For a prime index $\ell\mid m$, put $F=(256^\ell+1)/257$. The ordinary primes of $n$ are its prime divisors other than 2 and 257. The original unitary balance and seed valuation show that $F>1$ is a product of distinct ordinary primes. In the ordinary forest, the children of $p$ are the ordinary prime divisors of $p+1$. Each child is smaller than its parent.

Every prime factor $r$ of $F$ has $\operatorname{ord}_r(2)=16\ell$. Indeed $2^{8\ell}=-1\bmod r$, so the order divides $16\ell$ and fails to divide $8\ell$. To check exactness it remains to exclude $2^{16}=1\bmod r$. This would give $2^8=1$ or $2^8=-1\bmod r$. The former contradicts $2^{8\ell}=-1$, and the latter forces $r=257$. The only prime divisors of $16\ell$ are 2 and $\ell$, proving the assertion. Consequently $r=1\bmod8$, so 2 is a square modulo $r$. Fermat’s theorem at a square root of 2 shows $2^{(r-1)/2}=1\bmod r$. Hence $32\ell\mid r-1$.

For fixed $E$, the following two bounds on candidates with $e\le E$ are equivalent.

- There is a uniform upper bound $K$ on the smaller prime in every pair of distinct prime factors of $F$.
- There is a uniform upper bound $L$ on $\ell$ among candidates with composite $F$.

For composite $F$, take two different prime factors $r<q$. The congruence just proved gives $32\ell<r\le K$. Conversely, if $\ell\le L$ on composite quotients, all their factors are at most $256^L+1$. Prime quotients have no pair of factors.

Under either equivalent bound, it suffices to bound smaller pairs of shift factors in the prime-quotient case. In a composite-quotient forest every reachable vertex is at most its source root, itself at most $F\le256^L+1$. Every child of every such vertex obeys the same bound. For prime $F$, the forest has the single source root $F$.

The actual largest-child argument supplies a complementary lower bound. If $8\ell>3(257^e K\#)^2$, where $K\#$ is the primorial, the greedy path has a pair of ordinary prime factors greater than $K$, either at the source or at a visited shift. For prime $F$ that pair occurs at a shift. For composite $F$ there is already a source pair with both primes at least $32\ell+1$.

The uniform source and shift bounds remain open. The exact-order argument for binary roots builds on the earlier public fixed-257 two-root computation. The original balance, seed valuation and ordinary descendants use the contributions credited in the largest-child proof. [Earlier two-root calculation](PrimeBinaryRootsEarlyCharge.md) · [Order and residue proof](GreedySourceOrder.lean) · [Original-balance forest lemmas](GreedySourceComposite.lean)
