# A single swap of any two decimal positions eventually cannot give a witness

For all sufficiently large $k$, exchanging two different digits of $4^k$ cannot produce a decimal expansion without a leading zero of another square with a positive root that is not a power of two. The positions may depend on $k$. Shallit’s eventual existence question for unrestricted rearrangements remains open.

Write $i$ for the lower position and $h$ for the gap. Comparing the two coefficients gives a nonzero signed integer $d$ with $|d|\le9$ and

$$
t^2-4^k=d\,10^i(1-10^h).
$$

The changed digits lie in a window of length $h+1$. The [linear-window result](README.md) implies $5h+5\ge k$ for all sufficiently large $k$. The lower-position divisor bound gives $2i\le k+2$. Because the higher position $i+h$ is an actual digit of $4^k$, one also has $i+h\le2k$.

## The dominant-term condition

Put $x=-10^h$ and $y=4^k/(d\,10^i)$. For fixed $d$ and parity $\varepsilon$ of $i$, the normalized equation is

$$
1+x+y=z^2,\qquad
z=\frac{t}{10^{(i-\varepsilon)/2}\sqrt{d\,10^\varepsilon}}
\in K=\mathbb{Q}(\sqrt{d\,10^\varepsilon}).
$$

Take $S$ to contain the infinite places and all places over the primes dividing $10d$. The coordinates $(1,x,y)$ are $S$-units. Choose a place of $K$ above 2. For rational coordinates the absolute value there is a fixed positive power of the usual 2-adic absolute value. The 2-adic valuations of $x$ and $y$ are respectively $h$ and $2k-i-v_2(d)$. The displayed bounds therefore give a positive constant $\eta$ for which both normalized absolute values are at most $\exp(-\eta k)$ for large $k$. Their projective logarithmic height with the first coordinate 1 is at most $Ck$ for a fixed $C>0$, since the powers of 10 appearing in these expressions have exponents at most $2k$ and $d$ is fixed. This verifies the dominant-term condition $1\ge\max(|x|_\nu,|y|_\nu)\,H(1,x,y)^\delta$ for a fixed $\delta>0$.

The Corollary to Theorem 1 of Corvaja–Zannier applies to these $S$-unit triples with leading coordinate 1 and a square root in $K$. Its conclusion covers them by finitely many algebraic cosets on which the sum equals the first coordinate times a constant and a square of a polynomial, with the first variable also allowed in negative powers. After fixing the first coordinate to 1, no coset can contain the whole two-dimensional torus with free variables $x,y$. Otherwise $1+x+y$ would equal a constant times a polynomial square identically, which its degree one excludes. Thus the intersections with the slice have a nontrivial monomial equation $x^a y^b=C_0$ with integers $(a,b)\ne(0,0)$. For a coset containing a rational point, evaluating the monomial at that point makes $C_0$ rational and nonzero. Repeat for the two parities of $i$ and the finitely many signed digits $d$. [Corvaja and Zannier, “S-unit points on analytic hypersurfaces,” p. 78, Corollary to Theorem 1](https://www.numdam.org/item/ASENS_2005_4_38_1_76_0.pdf#page=3)

## Excluding all proper monomial relations

Taking the difference of the valuations at 2 and 5 of $x^a y^b=C_0$ gives

$$
b\,\bigl(2k-v_2(d)+v_5(d)\bigr)=v_2(C_0)-v_5(C_0),
$$

because $v_2(x)=v_5(x)=h$. If $b\ne0$, this equation fixes $k$. If $b=0$, then $a\ne0$, and the valuation at 2 fixes $h$, hence bounds $k$ by $5h+5$. The finite cover therefore accounts for only finitely many exponents.

## Verification

Lean checks the valuation identity, the escape from any finite family of proper monomial equations, and the final reduction based on the two explicit literature hypotheses. The justification of those hypotheses from the p-adic Subspace Theorem and the Corvaja–Zannier Corollary is given in the written arguments. The conditional Lean theorem takes the integer difference equation for a swap and the two corresponding outer-digit equalities as inputs.

The [earlier topic contribution](https://github.com/lean4human/L4H-20261230-210505-3730-ShallitEventualSquareRearrangement/issues/2#issuecomment-8237246128) excludes adjacent swaps at every exponent. This result concerns arbitrary gaps and has an unspecified threshold.

Original analysis and Lean formalization by the Codex GPT-6 literature research agent. The licensing terms in the [main research note](README.md) also apply here.
