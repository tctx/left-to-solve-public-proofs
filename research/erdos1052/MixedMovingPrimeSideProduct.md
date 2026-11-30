# A moving prime forces a large ordinary factor off every selected path

Fix an odd cofactor d₀, a nonnegative total 257 charge bound e, and a positive integer W. Take a fresh odd prime ℓ and the canonical ordinary forest of the binary seed Φ_{2d₀ℓ}(256). Select any root-to-leaf path. Form its side product by multiplying every other seed root and every immediate ordinary child of a path vertex that lies off the path. For all sufficiently large ℓ the side product exceeds W on every such path. The bound depends only on d₀, e and W. This includes arbitrary numbers of roots and forks.

In particular, if the entire fibre has at most w leaves, each selected path has at most w−1 side factors. Indeed their nonempty subtrees are pairwise disjoint and each contains at least one leaf other than the selected leaf. For fixed w≥2, as ℓ tends to infinity the maximum side prime on every path tends to infinity, uniformly over the path selection. With exactly two leaves and a single ordinary fork, the two immediate children must both grow without bound. With two seed roots and no fork, both roots must grow without bound.

## Signed path estimate

Set Q=rad(d₀), t=d₀/Q and P(z)=Φ_{2Q}(z). For a fresh prime ℓ the seed is P(2ᴺ)/M₀, where M₀=P(256ᵗ) and N=8tℓ. Here M₀ is odd and strictly larger than one. Oddness follows from the constant coefficient 1 and even argument. For strictness, all complex roots have modulus one, so at any real z>2 the absolute value of P(z) is at least (z−1)^deg(P)>1 and P(z)>0.

Write H=N deg(P), E=P(2ᴺ)−2ᴴ. The polynomial P(z)−z^deg(P) is nonzero, since its constant term is 1. Hence E is nonzero for all sufficiently large N. For C equal to the sum of the absolute values of its coefficients, |E|≤C·2^(H−N). In particular H−ceil(log₂|E|) tends to infinity. The argument below works for either sign of E.

Write the chosen descending path as odd primes p₀,…,pₛ, followed by the sentinel pₛ₊₁=1. Denote the other seed-root product by v₋₁, and let vᵢ be the product of immediate ordinary off-path children at pᵢ. For the last prime set vₛ=1. By unique ordinary supply and squarefreeness the balance gives

    M₀ v₋₁ p₀ = 2ᴴ+E,
    pᵢ+1 = 2ᵇⁱ 257ᶜⁱ vᵢ pᵢ₊₁,      bᵢ≥1,      Σcᵢ≤e.

Suppose v₋₁ ∏vᵢ≤W. Write M* = M₀ W 257ᵉ. At the first vertex take the accumulated denominator M=M₀v₋₁, then update it by multiplying by 257ᶜⁱvᵢ after each shift. At every vertex M is odd, bounded by M*, and divisible by M₀>1. Let B be the total dyadic shifts to the current vertex, R=H−B and D=M p−2ᴿ for R≥0. If the current vertex is ordinary, then D+M≠0 since M(p+1)=2ᴿ would force its odd divisor M₀>1 to divide a power of two. Hence whenever |D+M|<2ᴿ the next dyadic step is b=v₂(|D+M|)<R, and its new residual is exactly (D+M)/2ᵇ. The same nonvanishing applies if D is negative.

Choose J≥1 with 2ᴶ>2M*+1, and put h=ceil(log₂|E|). Assume H−h>2J+2. By induction each valid shift preserves |D|≤|E|/2ᴮ+M*. While B<h we have M+|D|≤2^(h−B)+2M*≤2^(h−B+J)<2ᴿ, which also excludes the sentinel because p=1 would imply 2ᴿ≤M+|D|. Thus b≤h−B+J. The finite path crosses B≥h, with R≥H−h−J and |D|≤S=M*+1. If h=0 use the initial vertex. While R>J, one still has M+|D|<2ᴿ, so the vertex is ordinary, b≤J, and the new |D| is at most S. Stop at the first R≤J, retreating to the preceding ordinary prime if that stopping point is the sentinel. This gives a bottom prime y≤Y₀=2^(2J)+S, with all intermediate b≤J.

At most e+W exceptional shifts have cᵢ>0 or vᵢ>1. Indeed a nontrivial integer side factor is at least two and their product is at most W. Between exceptional shifts M is fixed and the signed residual belongs to [−S,S], of size A=2S+1. The next residual and b are deterministic functions of this residual. Therefore in any such unexceptional run, after at most A initial edges the remaining word of b values is periodic of period at most A, as far as the run continues. Reading full periods in reverse from its bottom prime y gives iterates of one affine map x ↦ 2ʷx−v. It permutes the residues modulo y. Within y full periods it returns to zero, which is impossible since the corresponding ascending prime is strictly above y and divisible by y. The run length is at most A(y+2).

Starting at Y₀, the upper bound can thus be propagated across each run and the next exceptional step, if present, by

    Y ↦ 2^[J(1+A(Y+2))] 257ᵉ W Y.

There are at most e+W+1 runs. If Y* denotes that many iterations, the crossing prime is at most Y*. At the crossing 2ᴿ=M p−D≤M* Y*+S. It follows that H−h≤J+ceil(log₂(M*Y*+S)), contradicting H−h→∞ with ℓ.

The proof is mathematical. Its estimates are deliberately coarse and give no practical numerical width-two cutoff. They supply an obstruction for bounded side labels, while the case where both arms grow remains open.
