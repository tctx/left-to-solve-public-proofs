# A branch within sixteen shifts, uniformly in the charge

Let ℓ|m be prime in the sole-repeated-257 inventory and let F_s=(256^s+1)/257 for odd positive s. The fourteen residue classes modulo 257^8 isolated in SingleLeaf255PrimeIndex.md admit a local interpretation. If ℓ is outside those classes, then either F_ℓ has at least two ordinary prime factors, or the initially unary path from its prime root encounters a vertex with at least two ordinary children among its first sixteen vertices. This conclusion is independent of the exponent of 257 and of any branching farther down. In particular it applies to every prime index below 24,587,510,137,774,412,339.

To see this, assume the top has one ordinary root (so that root equals F_ℓ). Starting at s=ℓ the successive possible vertices up to the first mark or branch are

    q_j = 1 + (F_s−1)/2^j,    0≤j≤7.

The transitions at j<7 have dyadic shift exponent 1, and at j=7 have exponent 9 with next unmarked unary vertex F_(s−2). With one ordinary child, or at a leaf, the mod-255 rigidity lemma applies before and at the first mark. It requires the mark to spend a positive multiple of eight. Its index therefore belongs to the same two-block residue list as in the one-leaf argument. At j=7 a marked unary shift is impossible by the two nontrivial ordinary factors in F_(257^2) that occur there. All these deductions use only edges up to and including the first mark. They use nothing about the later descendants.

If all sixteen shifts were unary and unmarked, both F_(ℓ−2) and F_(ℓ−4) would have to be ordinary primes after their respective blocks. One of their indices is divisible by 3, so F_3=97·673 divides that value. This is impossible. Since ℓ≥241, both blocks stay in their stated range. An unmarked terminal cannot stop either block by itself because all intermediate odd quotients exceed one. This proves the local branch assertion. More precisely, outside the fourteen residues, the first exceptional shift is a branch and arises at one of the displayed q_j, in the s=ℓ or ℓ−2 block. It may also carry a 257 mark.

The only small-prime premises of the rigidity argument are 5 and 19 in the ordinary inventory; the global support classification gives both on all three arms. The local edge restriction was kernel-checked in SingleLeaf255Rigidity.lean. The finite list of residues has a separate exact replay in AuditSingleLeaf257Classes.py. The sixteen-shift consequence here is a written deduction. It proves the existence and location of a split; the uniform bound on its smaller prime remains open.
