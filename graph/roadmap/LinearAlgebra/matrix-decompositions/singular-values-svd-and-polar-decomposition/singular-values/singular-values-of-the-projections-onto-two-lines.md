# Singular values of the pair of projections onto two lines

Let $\ell_1$ and $\ell_2$ be lines through the origin of $\mathbb R^2$ meeting at the angle $\phi$, and let $p_1,p_2$ be the orthogonal projections of $\mathbb R^2$ onto them. The linear map

$$T:\mathbb R^2\to\ell_1\oplus\ell_2,\qquad Tv=(p_1v,\,p_2v),$$

into the orthogonal direct sum of the two lines, with $\lVert(a,b)\rVert^2=\lVert a\rVert^2+\lVert b\rVert^2$, has the [singular values](singular-values.md)

$$\sqrt{1+|\cos\phi|}\ \ge\ \sqrt{1-|\cos\phi|}.$$

In particular $T$ is injective if and only if $\ell_1\ne\ell_2$, and its smallest singular value is $0$ exactly when the lines coincide.

## Depends on

- [Singular values of a linear map](singular-values.md)

## Proof depends on

None.

## Expansion

The result is derived here. A good expansion states it in Lean, or adds a published source for it.

## Sources

The result is derived here.
