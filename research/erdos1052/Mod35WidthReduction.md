# Localizing the prime-fibre width to shifts divisible by 32

For a complete ordinary forest of the fixed-257 reduction let W count vertices p with 4 dividing p+1, H count those with 32 dividing p+1, and C be its total 257 charge. Then

    W ≤ 14H + 14C + 63.

This applies to each individual prime-index fibre. Combined with LargestPrimeFibreWidth.md, a uniform bound on just its primes p≡31 modulo 32 suffices to bound its prime index at fixed repeated exponent. It also yields compulsory intervals containing a 31 modulo 32 vertex in that fibre, for sufficiently large indices, by the localization argument below. The proof uses the finite forest's size-independent sum of ranks, with no bound on binary exponents along other paths.

## A bounded change of residue class on small-dyadic unary edges

Let p+1=2^bq on an unmarked unary shift with b=1 or 3. Remove the cases where p or q is 5 or 7. The following rank is indexed by x modulo 35 in the order 0 through 34:

    0,0,2,2,4,0,5,0,0,4,0,5,1,5,0,0,3,4,3,6,0,0,0,1,4,0,3,3,0,0,0,3,0,4,4.

It satisfies R(p)+[b=3]≤R(q). This is a finite table on the two allowed transitions with invertible endpoints modulo 35. The reason behind the bounded rank is visible modulo 5. The residue 1 loops under b=1 or moves to 2 under b=3. The residue 2 must move to 3 under b=1. Once in residue 3 only b=3 is possible. During consecutive b=3 moves the prime decreases by 1 modulo 7 at each move, so the run is bounded. An initial residue 4 adds at most one step before the other states. Computing the maximal number of b=3 moves reachable from each residue gives the displayed ranks and maximum 6.

For good parents sum the displayed inequalities. Each child q occurs at most once, by supply uniqueness; thus the sum of all the child ranks is at most the sum of the ranks of the entire vertex set. After cancelling the good parent ranks, at most 6 per excluded vertex remains. Adding one more for a possible wide vertex amongst the excluded ones gives W≤7D, where D is their number.

## The excluded vertices

Write p+1=2^b257^c times the product of its ordinary children. Let B and L be the numbers of branch vertices and leaves. Total child occurrences are at most the number of ordinary vertices, since the children of distinct parents are disjoint. Counting zero-child, unary, and multichild vertices gives B≤L. Every unmarked leaf with b<5 is 3 or 7, since its value is 2^b−1. Consequently L≤H+C+2.

There are at most three unmarked even-b vertices. At most one ordinary h is 2 modulo 3, since such an h must supply 3. For an ordinary p other than 3 or h, p is 1 modulo 3. If this p is unmarked and b even, its children have product 2 modulo 3, so include h. At most one parent can supply h.

Exclude the H high shifts, the at most C marked shifts, the at most three unmarked even-b shifts, all B branches, the possible vertices 5 and 7 and the possible suppliers of 5 and 7 (at most four total). These exclusions also cover all leaves. Each remaining vertex is an unmarked unary parent of exponent 1 or 3 with both endpoints coprime to 35. Thus D≤H+C+3+B+4≤2H+2C+9. The stated inequality follows.

## Localization

For a fixed crossing budget E and threshold Y, choose disjoint successive intervals each of which, for all sufficiently large prime indices, must contain a wide vertex of this fibre as in LargestPrimeFibreWidth.md. If none above Y up to the last endpoint were 31 modulo 32, apply the same rank inequality to its truncation at the last endpoint. This is downward closed and remains an ordinary forest. All H vertices in that truncation are at most Y, hence H≤Y. Its charge is at most E, so its number W of wide vertices is at most 14Y+14E+63. Choosing one more interval yields a contradiction. All endpoint choices are effective from the wide localization theorem.
