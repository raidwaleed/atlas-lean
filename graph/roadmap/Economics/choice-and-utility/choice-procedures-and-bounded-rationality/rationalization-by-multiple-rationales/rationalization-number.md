# Rationalization number

Let $X$ be a finite set, $\mathcal D$ a family of nonempty subsets of $X$ and $c$ a choice function on $\mathcal D$, so $c(A) \in A$ for every $A \in \mathcal D$. The *rationalization number* $r(c)$ is the least $K \ge 0$ for which $c$ has a [rationalization by multiple rationales](rationalization-by-multiple-rationales.md) with $K$ strict linear orders on $X$. There is such a $K$, because $|X|$ orders suffice: for each $x \in X$ take an order that ranks $x$ first.

## Remarks

The source's claims beyond the statement above. If $X$ is nonempty, $N = |X|$ and $c$ is defined on all nonempty subsets of $X$, then $1 \le r(c) \le N$, and $r(c) = 1$ exactly when $c$ picks the greatest element of every menu for one fixed strict linear order on $X$.

Derived here: the same holds for a choice function on any nonempty family $\mathcal D$ of menus, because a rationalization with no orders leaves every menu out, and one with a single order is that order. If $\mathcal D$ is empty, then $r(c) = 0$.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 1 (definition of $r(c)$) and the opening of Section 2 (the bound $N = |X|$). The source uses the variant for a family of menus for its median procedure in Section 3.2.
