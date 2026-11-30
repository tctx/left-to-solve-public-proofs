# Every increasing unary prime ray has a unique shift prefix

Consider an infinite strictly increasing sequence of odd primes satisfying
`p_(i+1) = 2^b_i p_i − 1` with positive integral shifts. For every starting
index s, set p = p_s and h = ord_p(2). The infinite word

    b_s mod h, b_(s+1) mod h, b_(s+2) mod h, …

has a nonempty finite prefix which occurs exactly once in this word.

**Proof.** Reindex at s. On the field of p residues let g_i be the affine
permutation x ↦ 2^b_i x − 1. This permutation depends only on b_i modulo h.
Write H_0 for the identity and H_n = g_(n−1) ⋯ g_0, with the rightmost map
applied first. Then H_n(0) is the residue of p_(s+n). For n > 0 this
residue is nonzero because p_(s+n) is prime and exceeds p.

The set V of all H_n is finite because these maps are affine permutations
of a finite field. Choose N ≥ 1 so that every element of V has already
appeared among H_0,…,H_N. Suppose the prefix of N letters occurs again
at offset t > 0. For each i from 0 through N, recurrence of the letters
gives H_(t+i) = H_i H_t. Thus right multiplication by H_t sends V into
V. This multiplication is injective, so its image equals V. In particular
some H_(t+i) is the identity. Its value at zero would be zero, contradicting
the preceding paragraph. This proves the assertion.

**Several rays.** In any collection of such rays, even one with an arbitrary
number of additional components and arbitrary Euler products, no ray can
have an eventually recurrent shift word. Here recurrence means that every
finite prefix occurs again arbitrarily far out. A recurrent word maps to a
recurrent word on reducing each letter modulo a fixed h. Starting at its
recurrent suffix therefore contradicts the theorem.

For finitely many rays, the same conclusion applies to the joint binary
schedule. For each ray put a one on its cumulative shift positions and
zeros in between, and form the vector of these bits at every time. The
vector word cannot have a recurrent suffix. Otherwise project that suffix
to any one ray. In a recurrent word each suffix is recurrent, since each
finite segment lies in a prefix whose later copies reproduce the segment.
Start at a one in the projected suffix. For every finite list of successive
gaps, the binary block from this one through the last indicated one recurs
later. Its gaps give a second copy of the shift prefix. This contradicts
the theorem for the prime at the starting one. The individual rays can use
different gaps and different starting offsets.

**Relation to the unitary-perfect-number problem.** The fixed-core argument
in team note 540477 by N0t-Matt extracts a suffix of this type under a
bound on the number of exterior simple primes. The one-ray rational
Euler-product argument forces eventual periodicity and hence gives a
contradiction. The unique-prefix condition applies separately to each
extracted unary ray even when only the product of their masses is rational.
It leaves open the existence of rays with nonrecurrent schedules and the
rationality of products of several such ray masses. This is a paper proof.
