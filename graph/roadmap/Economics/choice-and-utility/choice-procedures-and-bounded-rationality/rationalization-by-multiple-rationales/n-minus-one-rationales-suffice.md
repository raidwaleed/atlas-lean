# Every choice function on N ≥ 2 alternatives has a rationalization by N − 1 orders

Let $X$ be a finite set with $N \ge 2$ elements. For every choice function $c$ on the nonempty subsets of $X$, the [rationalization number](rationalization-number.md) satisfies $r(c) \le N - 1$. That is, there are $N - 1$ strict linear orders on $X$ such that, for every nonempty $A \subseteq X$, the element $c(A)$ is the greatest element of $A$ for at least one of them.

## Proof sketch

Let $b \ne c(X)$. For each $a \ne b$ take a strict linear order $\succ_a$ with $a$ first and $b$ second. If $c(A) = a \ne b$, then $\succ_a$ rationalizes the choice. If $c(A) = b$, then $A \ne X$, so some $x \notin A$; in $\succ_x$ the only element above $b$ is $x$, which is not in $A$, so $b$ is the $\succ_x$-greatest element of $A$. These are $N - 1$ orders.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 2, Proposition 1 and its proof. The page states the bound for $N \ge 2$.
