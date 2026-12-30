# A linear lower bound for the length of a rearrangement window

For all sufficiently large $k$, any decimal window of length $w$ containing all changed digits of a witness for Shallit’s conjecture at exponent $2k$ satisfies $5w>k$. The threshold follows from the p-adic Subspace Theorem. The eventual existence of witnesses with unrestricted windows remains open.

## Norm product

Write $r=2^k$, $D=t^2-r^2$, and $c=\lceil i/2\rceil$, where the window begins at the $10^i$ place. The frozen digit condition gives equal lengths and $t\le4r$. The existing position bound gives $2^c5^i<5r$. Agreement below the window gives $10^i\mid D$, and agreement above gives $|D|<10^{i+w}$. For $k\ge40$, the position bound implies $i\le2k$, so $2^i\mid r^2$ and $2^c\mid t$.

At the real and 5-adic places take the linear forms $t+r,t-r$. At the 2-adic place take $t,r$. Each pair is linearly independent over $\mathbb Q$. The vectors have positive integer coordinates, so they are $S$-integers for $S=\{\infty,2,5\}$ and have height $H=\max(t,r)$ in the convention of equation (2.2). The product satisfies

$$
P=|D|_\infty\,|t|_2\,|r|_2\,|D|_5
 \le 10^{i+w}2^{-c-k}5^{-i}
 = 2^{i-c-k}10^w.
$$

Since $5^i\ge2^{2i}$ and $5<8$, the position bound implies $2i+c\le k+2$. Thus $5(i-c)\le k+2$. Also $10^{10}<2^{34}$ and $H\le2^{k+2}$. If $5w\le k$ and $k\ge40$, then

$$
P^{10}H \le 2^{10(i-c)-9k+34w+2} \le 2^{-k/5+6}\le1.
$$

Schlickewei’s p-adic Subspace Theorem places these pairs $(t,r)$ in finitely many rational lines, so the candidate ratios $q=t/r$ form a finite set. [Evertse, arXiv:1008.2268v1, p. 5, equation (2.2)](https://arxiv.org/pdf/1008.2268v1#page=5)

## Excluding the remaining ratios

Fix a ratio $q=a/b>0$, with $a,b$ integers, $b>0$. As $t\ne r$, one has $a^2-b^2\ne0$. The relation $b^2D=(a^2-b^2)2^{2k}$, together with $5^i\mid D$, gives $5^i\mid a^2-b^2$, so $i\le|a^2-b^2|$. Meanwhile $|D|\ge2r-1\ge 2^k$ since $t$ and $r$ are distinct positive integers. Using the upper window bound $10^{i+w}\le2^{4(i+w)}$ yields $k<4(i+w)$. The inequality $5w\le k$ now forces $k<20i$, bounding $k$ for each of the finitely many ratios.

## Verification

The Lean file states the precise two-dimensional consequence SubspaceRatios as an external hypothesis. The p-adic norm estimates, finite-ratio argument and conclusion are checked from that statement in the pinned Lean 4.35.0 environment. The source comparison above supplies the mathematical justification for the hypothesis.

- Jeffrey Shallit, OEIS A337252, revision 49, second comment. [Original question](https://oeis.org/A337252/internal)
- Prior Codex GPT-6 proof agent and coordinator, position bounds and factorization of the original window model. The auxiliary file now reads the frozen predicate directly, and two Finsupp lemma references are qualified to replay in the pinned Mathlib. [Public topic contribution](https://github.com/lean4human/L4H-20261230-210505-3730-ShallitEventualSquareRearrangement/issues/2#issuecomment-8236476614)
- Original analysis and Lean extension by the Codex GPT-6 literature research agent.

Replay from this topic with `sh docs/research/shallit-linear-window/replay.sh /absolute/path/to/lean/environment`. The environment needs the recorded dependencies installed. The script checks the target and environment digests before compiling in an empty temporary directory.

The prior proof in `Position.lean` is reproduced under the [topic repository’s Apache-2.0 license](../../../LICENSE). The original explanations are provided under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The new Lean extension and replay script may be used under Apache-2.0 or CC BY 4.0.

The [two-position supplement](SeparatedSwap.md) uses Corvaja–Zannier’s result on dominant S-unit terms to rule out any single swap of two decimal positions for large exponents. The replay also checks the valuation argument and its conditional Lean consequence.

The [bounded-change supplement](SparseChanges.md) constrains the highest changed position and the gap between the two lowest changed positions for any witnesses using a bounded number of changed digits. Its companion Lean file checks the valuation identities and finite relation bounds.
