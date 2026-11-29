# Dyadic occupancy for finitely many limiting rays

Work under the prime-index limit hypotheses in PrimeFibreLimit.md. Write T=257^(C+1)/2^H for the limiting Euler product. Suppose a finite downward-closed core K contains all marked vertices and branching and that its exterior consists of finitely many uncharged unary continuations. Write q_i for the last core vertex of each ray, D for the product of the other exposed tops of K, and S_K,C_K for its valuations. Ordinary supply has multiplicity one, so internal ordinary factors cancel and the core mass is 2^S_K 257^C_K/(D ∏q_i).

On ray i put s_0=0, s_j=b_1+...+b_j where p_j=2^b_j p_(j-1)-1 and p_0=q_i. Thus X_i=lim p_j/2^s_j=q_i-Σ_j 2^(-s_j), summing j≥1. The exterior ray mass telescopes to q_i/X_i. Consequently
     
    ∏ X_i = 2^(H+S_K)/B,    B=257^(C+1-C_K)D.
     
Here B is odd and divisible by 257 since C_K≤C. The product is non-dyadic. This is an extra consequence of the actual balance equation.

Let k be the number of rays, N_i(x) the number of positive s_j≤x on ray i, and write ∏X_i=Σ c_n 2^(-n) by expanding the k factors. The c_n are integers. Their support lies in the sum of the k sets {0}∪{s_j}. The triangle inequality on the expansion gives Σ_(n≤x)|c_n|≤∏(q_i+N_i(x)). Counting weak compositions gives |c_n|≤(∏q_i) binom(n+k-1,k-1).

For every h≥0, subtract the integer Σ_(n≤h)c_n 2^(h-n) from 2^h ∏X_i. The absolute remainder is at least 1/B. Sum this inequality for 0≤h<L. Each coefficient n≤2L enters with total weight at most one. The rest contributes O((L+1)^(k-1)2^(-L)), by the coefficient bound. It follows that

    ∏(q_i+N_i(2L)) ≥ L/B - O((L+1)^(k-1)2^(-L)).

In particular the product of the k counts (1+N_i(L)) is Ω(L). At least one ray has Ω(L^(1/k)) positions below L for each sufficiently large L, with the identity of that ray allowed to vary. Since p_j/2^s_j stays between q_i-1 and q_i, these counts apply to prime-vertex heights as well. Two rays each with o(√L) positions are impossible.

Summing instead for L≤h<2L yields Σ_(L<n≤3L)|c_n|≥L/B-o(1). Every contributing tuple has a coordinate >L/k. If the support sumset has a gap (h,h+g], its remainder bound is O((h+g+1)^(k-1)2^(-g)), giving g≤(k-1)log₂(h+g+1)+O(1). These bounds require neither periodicity of the individual rays nor assumptions about primes in the rays.

The constant 1/B in the average can be improved. In every block of ceil(log₂ B)+1 consecutive iterates, some distance of 2^h∏X_i to the nearest integer is at least 1/4. Otherwise all those distances double at each step while starting at ≥1/B. This gives a lower bound floor(L/(ceil(log₂ B)+1))/4 for the summed remainders.

The argument permits dense aperiodic rays. Ruling out the remaining configurations needs further input about prime rays or their simultaneous binary expansions.
