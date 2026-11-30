# Quartic residuosity at a charged repeated root

Let p be a prime with p≡1 mod 8 and p≡−1 mod 257. Write p=x²+y², choosing the associate π=x+iy that is primary in the Gaussian integers. Then 257 is a fourth power modulo p exactly when x+16y is a quadratic residue modulo 257.

Indeed λ=1+16i and its conjugate are primary primes of norm 257, and 257=λ λ̄. Quartic reciprocity across either prime has positive sign since (257−1)/4 is even. Thus the quartic symbol (257/π)₄ is the product (π/λ)₄(π/λ̄)₄. The second factor is the complex conjugate of (π̄/λ)₄, hence its inverse. Reduction modulo λ sends i to 16. Put z=x+16y and w=x−16y in the field of 257 elements. The product of symbols is represented there by (z/w)⁶⁴. Since zw=p≡−1, this is z¹²⁸, the quadratic character of z. The only resulting values are ±1. The primary quartic reciprocity formula is stated in [the BRICS research report on reciprocity algorithms](https://www.brics.dk/RS/03/8/BRICS-RS-03-8.pdf).

## A prime child above ten trillion

At k=19 take

    p = 1,378,678,062,943,567,873
    U = 10,436,782,259,713
    (U+1)/2 = 5,218,391,129,857
    d = 73,044,992,179 = 283 · 487 · 529999.

The three displayed values p, U and (U+1)/2 are prime, p+1=2·257²·U, and v₂(p−1)=21. Direct modular powering gives 257^(2¹⁹d)≡−1 mod p and 257^((p−1)/4)≡−1 mod p. Also p=448841727²+1084997312². The quadratic character test gives the same negative sign. [ChargedRootQuarticAudit.py](ChargedRootQuarticAudit.py) verifies the primality assertions by complete recursive Lucas certificates and checks the numerical identities using integer arithmetic. This candidate satisfies the displayed local arithmetic and gives two successive prime ordinary child labels. Its occurrence in an entire unitary-perfect solution is unproved.

## Prescribing higher child digits

Fix k≥1, a positive charge s, a precision h≥1 and any 257-adic unit u modulo 257ʰ. Infinitely many rational primes satisfying the arithmetic constraints above with 257 a quadratic nonquartic have exactly this s and satisfy U≡u mod 257ʰ.

To prove this, let c=−1+2·257ˢu modulo 257^(s+h). Lift the simple root 16 of I²+1 modulo 257 to a root I modulo 257^(s+h). Specify π=x+iy there by x+Iy=3 and x−Iy=c/3. The two coordinates are uniquely determined because 2I is invertible. The norm is c. Independently require π≡1+2^(k+1) modulo 2^(k+3). Together these conditions define an invertible Gaussian residue class. By the prime ideal theorem in ray classes and principality of ideals in the Gaussian integers, this class contains infinitely many Gaussian prime elements. Both coordinates are nonzero modulo 257 since 3²≠±1 there. Each of these Gaussian primes thus has rational prime norm. The norm p has v₂(p−1)=k+2, exact charge s, and the indicated child residue. See the [MIT lectures on ray classes and the prime density theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_full_lec.pdf).

The quadratic character of 3 modulo 257 is −1, so the criterion makes 257 a quadratic nonquartic at every such p. In the cyclic group modulo p its order has 2-adic valuation k+1. The odd part d of that order then satisfies 257^(2ᵏd)≡−1 mod p. Consequently a condition on any finite number of 257-adic digits of U, even with positive charge and exact 2-adic valuation prescribed, cannot by itself give quartic residuosity. The argument does not impose primality or a complete descendant forest on these general U.
