# Prime bases on branches with boundedly many repeated odd primes

Fix integers r,t≥0. Among all primes z, those that occur in a unitary perfect number n under the following conditions have relative natural density zero:

* At most r distinct odd primes divide n to an exponent greater than one.
* The exponent e=v_z(n) is positive and v₂(e)=t.

The claim includes simple prime divisors when t=0. It requires no bound on v₃(n) or on any other specified valuation. The odd part of e and the number of simple prime divisors can vary freely.

Choose r+1 distinct odd primes h. For each eligible n, at least one of them satisfies v_h(n)≤1. Fix one such h temporarily. Let p be an odd prime with p≡−1 modulo h that divides z^(2^t)+1. Because e/2^t is odd, p divides z^e+1, hence divides 2n by the unitary divisor product. If v_p(n) is odd then p+1 divides p^v_p(n)+1, supplying h on the left of that product. Distinct such p supply separate copies of h. At most one can do so, because h is odd and v_h(2n)≤1. Every other such p has a positive even exponent and is one of at most r repeated odd primes. Thus there are at most r+1 such p.

Consider primes p satisfying the additional condition p≡1 modulo 2^(t+1). The two congruences specify one invertible class modulo h·2^(t+1), so the sum of 1/p in the class diverges. For each such p exactly 2^t unit classes of z solve z^(2^t)≡−1 modulo p, by cyclicity. Given ε>0, select r+2 disjoint finite groups of these p with no-hit fraction ∏(1−2^t/(p−1)) below ε/(r+2) in every group. An admissible z must miss an entire group. By the Chinese remainder theorem and the prime number theorem for each fixed modulus, the upper relative natural density of such z is at most ε. This proves density zero for the fixed h. The union over the original finite choice of r+1 primes h still has density zero. [Divergence of prime reciprocals in a reduced progression](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/) · [Prime number theorem in arithmetic progressions](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/)

In particular, for each fixed r, the prime divisors occurring to an odd exponent anywhere on these branches form a relative-density-zero set. If z and e are sampled independently and uniformly from primes up to Z and integers 1≤e≤E, the fraction of feasible pairs tends to zero as min(Z,E) tends to infinity. For fixed T the exponents with v₂(e)≤T use a finite union of the sets just proved sparse. The remaining asymptotic fraction of exponents is 2^(−T−1); then let T grow. This is a paper argument. The assertion on an unrestricted single prime z with unrestricted v₂(e) remains open by this method.
