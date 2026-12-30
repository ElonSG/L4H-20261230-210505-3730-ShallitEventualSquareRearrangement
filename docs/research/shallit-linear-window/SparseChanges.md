# Position constraints on rearrangements with a bounded number of changed digits

Fix a positive integer $M$. Consider witnesses at exponents $2k$ whose squares differ from $4^k$ at at most $M$ decimal positions. Along any such sequence with $k$ tending to infinity, the highest changed position lies within $o(k)$ of the leading position, the lowest changed position has index $o(k)$, and the gap between the two lowest changed positions is $o(k)$. The unrestricted eventual question remains open.

Let the changed positions be $i_0<\cdots<i_{m-1}$, numbered from zero, and let $d_j\ne0$ be the signed digit differences, so

$$
D=t^2-4^k=\sum_{j=0}^{m-1} d_j10^{i_j},\qquad |d_j|\le9.
$$

A nontrivial digit permutation changes at least two positions. For a sequence of exponents tending to infinity we may pass to a subsequence with a fixed $m\le M$ and fixed coefficients $d_j$. All positions are bounded above by $2k$, since the decimal digit length of $4^k$ is at most $2k+1$.

Both arguments use the Corollary to Theorem 1 of Corvaja–Zannier with a leading coordinate 1. In the slice where that coordinate is 1, the conclusion is a finite cover by algebraic cosets on which $1$ plus the sum of the remaining coordinates is a constant times a polynomial square. An intersection with the slice is specified by monomial equations with integer exponents. The right-hand sides of those equations are rational whenever the intersection contains a rational point. [Corvaja and Zannier, “S-unit points on analytic hypersurfaces,” p. 78](https://www.numdam.org/item/ASENS_2005_4_38_1_76_0.pdf#page=3)

## The highest changed position

Let $L$ be the index of the leading digit of $4^k$. Suppose $L-i_{m-1}\ge\epsilon k$ along an unbounded sequence, for some fixed $\epsilon>0$. Normalize by $4^k$ and put $x_j=d_j10^{i_j}/4^k$. The square equation becomes

$$
1+\sum_j x_j=(t/2^k)^2.
$$

These rational coordinates are $S$-units for a fixed finite set of places. At the real place, $|x_j|\le9\,10^{-\epsilon k}$ because $4^k\ge10^L$. The projective logarithmic height of $(1,x_0,\ldots,x_{m-1})$ is $O(k)$, so the Corollary’s dominant-term condition holds for some fixed positive exponent.

There is a coset whose intersection with the slice contains an unbounded subsequence. For any fixed equation $\prod_j x_j^{a_j}=C$ defining this coset in the slice, compare the 2-adic and 5-adic valuations. Since $v_2(10)=v_5(10)$, the difference of valuations yields

$$
\sum_j a_j\bigl(v_2(d_j)-v_5(d_j)\bigr)
 -2k\sum_j a_j=v_2(C)-v_5(C).
$$

The exponent sum must vanish since $k$ is unbounded. The intersection with the slice is therefore invariant under the common scaling $x_j\mapsto\lambda x_j$ with $\lambda\ne0$. Choose a point of the subsequence in the intersection. There $\sum_j x_j\ne0$ because $t\ne2^k$. Restricting the polynomial-square identity to its scaling curve gives $1+\lambda\sum_j x_j$ as a constant times a polynomial square in $\lambda$. Its degree one gives a contradiction.

## The lowest changed position

If the lowest changed index satisfies $i_0\ge\epsilon k$, use the same normalization by $4^k$ but take the place above 5. Each normalized term has 5-adic valuation $i_j+v_5(d_j)\ge\epsilon k$, since $4^k$ is a 5-adic unit. The logarithmic height stays $O(k)$. The same Corvaja–Zannier cover and the same diagonal scaling argument give a contradiction, so $i_0=o(k)$.

## The two lowest changed positions

Suppose $i_1-i_0\ge\epsilon k$ for some $\epsilon>0$ along an unbounded sequence. Normalize by the lowest changed term $d_0 10^{i_0}$, using coordinates

$$
x_j=(d_j/d_0)10^{i_j-i_0}\quad(j>0),\qquad y=4^k/(d_0 10^{i_0}).
$$

After fixing the parity of $i_0$, $1+\sum_{j>0}x_j+y$ is a square in the fixed field $\mathbb Q(\sqrt{d_0 10^{i_0\bmod 2}})$. All coordinates are again $S$-units for a fixed finite set. At a place above 2 the absolute values of all $x_j$ tend to zero exponentially in $k$. The previously checked lower-position bound $2^{\lceil i_0/2\rceil}5^{i_0}<5\cdot2^k$ implies $2i_0\le k+2$. Hence $v_2(y)=2k-i_0-v_2(d_0)$ also grows at least linearly with $k$. The logarithmic height remains $O(k)$, verifying the dominant-term condition in this case. [Previously verified lower-position bound](https://github.com/lean4human/L4H-20261230-210505-3730-ShallitEventualSquareRearrangement/issues/2#issuecomment-8236476614)

Consider a coset containing an unbounded subsequence. Every equation $\prod_{j>0}x_j^{a_j}y^b=C$ yields

$$
\sum_{j>0} a_j\bigl((v_2-v_5)(d_j)-(v_2-v_5)(d_0)\bigr)
 +b\bigl(2k-(v_2-v_5)(d_0)\bigr)=(v_2-v_5)(C).
$$

Thus $b=0$ in every defining equation. Varying $y$ alone leaves all those equations valid. With the remaining coordinates fixed at a point of the subsequence, the square identity becomes affine of degree one in $y$, again impossible for a constant times a polynomial square.

## Verification

The auxiliary Lean file verifies both finite-product valuation identities and the bound on $k$ whenever the required exponent sum or square-coordinate exponent is nonzero. The use of the Corvaja–Zannier cover, the verification of its dominant-term condition, and the restriction of the polynomial identities are given above in ordinary mathematics.

Original analysis and Lean formalization by the Codex GPT-6 literature research agent. The licensing terms in the [main research note](README.md) also apply here.
