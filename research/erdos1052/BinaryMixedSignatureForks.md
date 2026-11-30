# Single-leaf exclusions for binary divisors with composite radical

Let $a=8m$ be the binary exponent on the sole-repeated-257 arm. For an odd divisor $d>1$ of $m$, write $r=\operatorname{rad}(d)$, $t=d/r$, $X=256^t=2^L$, and $F=\Phi_{2r}(X)$. Let $r$ have at least two distinct prime factors. Its canonical ordinary forest has the following restrictions.

* If $r$ has an even number of prime factors, the forest has at least two leaves.
* If $r$ has an odd number of prime factors, one leaf requires $257\mid\varphi(r)+2$. On the actual 5-and-19 support it further requires $F\equiv1-X-X^2\pmod{257^8}$.
* Fix odd $t$ and an even-support squarefree $Q>1$. Among labels with $r=Q\ell$, where $\ell\nmid Q$ is a moving odd prime and $257\nmid tQ\ell$, the second congruence admits at most one class of $\ell\pmod{257^7}$.

The companion Lean file BinaryEvenRadicalFork.lean proves the even-support result and sums it over the canonical binary fibres of the original balance. Writing $D=\{d>1:d\mid m\}$, it gives at least $|D|+|\{d\in D:\mu(\operatorname{rad}(d))=1\}|$ ordinary leaves. The odd-support and moving-prime results below are paper deductions.

Different roots of a squarefree fibre have disjoint descendant trees, each with a leaf. Thus a one-leaf fibre is a unary path beginning at the prime $F$. At each edge including the terminal edge, its next odd ordinary factor $q$ (or the terminal sentinel 1) satisfies $p+1=2^b257^c q$.

## The first dyadic block

Since $r$ is odd with at least two prime factors, $\Phi_{2r}(1)=\Phi_{2r}(-1)=1$. For the negative argument this follows also by evaluating $\Phi_{2r}(Y)\Phi_r(Y)=\Phi_r(Y^2)$ at $-1$ and using positivity. In particular $F=1\pmod{255}$ and $F=1\pmod{257}$. Up to degree two the Möbius product is $(1+Y)^{\mu(r)}\pmod{Y^3}$, because all odd divisors other than one are at least three.

For even support, $F=1+X+X^2B$. Set $K=(F-1)/X=1+XB$. For odd support, $F=1-X+X^2A$, where $A=1\pmod X$; take $K=XA-1$. In both cases $257\mid K$ and $3\mid K$. All putative path vertices $1+2^{L-j}K$ for $0\le j<L$ are 1 modulo 257. For $j<L-1$ each shift has exact dyadic valuation one and forces the next displayed vertex if the path is unary. None can be terminal, because the unmarked odd factor exceeds one.

For even support the shift at $j=L-1$ equals $4U$, where $U=(K+1)/2=1+XB/2$. Thus $U=1\pmod8$, and $U=2\pmod3$. Any ordinary prime with these two residues must branch: its shift contains 3, and a single child would be 3, so its shift would be $2\cdot257^c\cdot3\equiv6\pmod8$, a contradiction. This proves the first conclusion with no hypothesis on local charges.

For odd support the shift at $j=L-1$ equals $2X A$. The odd vertex $A$ must therefore occur. It is 1 modulo 256 and modulo 3. Moreover $A=(F-1+X)/X^2\equiv-1\pmod{257}$. Let $c=v_{257}(A+1)>0$. A unary successor $q=(A+1)/(2\cdot257^c)$ is 1 modulo 128. If $c$ is odd, this successor is 2 modulo 3, so it must branch by the preceding modulo-8 argument. Even the abstract forest thus needs $c\ge2$. On actual support, every unary edge from a vertex congruent to 1 modulo 255 goes to another such vertex, and $b+c=1\pmod8$. Applying this established edge theorem along the path through $A$, where $b=1$, gives $8\mid c$. This proves $F-1+X+X^2\equiv0\pmod{257^8}$. [Verified edge theorem](https://github.com/tctx/left-to-solve-public-proofs/blob/codex/erdos1052-scout/research/erdos1052/SingleLeaf255Rigidity.lean)

## The moving-prime restriction

At $-1$ the derivative of $P=\Phi_{2r}$ equals $-\varphi(r)/2$. One proof uses reciprocity $P(Y)=Y^{\varphi(r)}P(1/Y)$ and $P(-1)=1$. As $X=(-1+257)^t\equiv-1+257t\pmod{257^2}$, the necessary divisibility $257^2\mid A+1$ implies $257\mid t(\varphi(r)+2)$. The binary seed has 257 valuation one, so $257\nmid m$ and consequently $257\nmid t$.

Fix $Q,t$ as in the last conclusion and put $P=\Phi_{2Q}$. For each distinct moving prime $\ell\nmid Q$, $F_\ell=P(X^\ell)/P(X)$. Here $P(X)\equiv1\pmod{257}$. If $257\mid\varphi(Q)$ the first-order restriction already excludes all choices. Otherwise $P'(-1)=-\varphi(Q)/2$ is a unit modulo 257. For distinct odd $l,s$, the integer divided difference of $P$ at $X^l,X^s$ reduces to $P'(-1)$ modulo 257, so is a unit as well. As $v_{257}(X^2-1)=1$, the lifting-the-exponent formula gives
$$
 v_{257}(F_l-F_s)=v_{257}(X^l-X^s)=1+v_{257}(l-s)
$$
for the two eligible primes. Two solutions of the same prescribed congruence on $F_l\pmod{257^8}$ must therefore agree modulo $257^7$. The surviving residue need not be a prime or produce a valid solution.

For an arithmetic example, choose $Q=241\cdot251$, $t=1$. The single surviving residue is $23,779,014,591,189,086\pmod{74,051,159,531,521,793}$, whose first positive odd representative is $97,830,174,122,710,879$. When $t=241$ the first odd representative instead is $61,435,619,604,880,445$. These are necessary conditions on the indicated label. They do not assert the existence of a compatible unitary-perfect number. The companion script BinaryMixedSignatureLift.py lifts each of seven digits separately, testing the exact congruence by modular alternating geometric sums. Substitution by direct modular powers modulo $257^9$, division by 257, and inversion of the unit terms gave the same residues.
