# A saturated cell-indicator regression reproduces cell means

Let finitely many observations $i$, with real responses $y_i$, each belong to one of finitely many cells $c$, and regress $y$ without intercept on the cell indicators: the design matrix $X$ has entry $X_{ic} = 1$ when observation $i$ belongs to cell $c$ and $0$ otherwise. Call a coefficient vector $b$ a *least-squares solution* when it minimizes $\lVert y - Xb \rVert$. For a nonempty cell $c$ let $\bar y_c$ be the mean of the responses of its observations. Then:

1. $b$ is a least-squares solution if and only if $b_c = \bar y_c$ for every nonempty cell $c$;
2. every least-squares solution gives each observation the mean of its cell as its fitted value, $(Xb)_i = \bar y_{c(i)}$;
3. for any values $v_c$ prescribed on the empty cells there is a least-squares solution with $b_c = v_c$ on every empty cell, so the coefficients of empty cells are not identified.

## Proof sketch

One proof uses:

- [Least-squares fitted values are the orthogonal projection onto the column space](fitted-values-are-the-orthogonal-projection.md): least-squares solutions are exactly the solutions of the normal equations, with a unique fitted vector.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
