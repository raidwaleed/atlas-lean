# On N ≥ 2 alternatives the second-best procedure needs ⌈log₂ N⌉ rationales

Let $X$ be a finite set with $N \ge 2$ elements and $\succ$ a strict linear order on $X$. A choice function $c$ on the nonempty subsets of $X$ *follows the second-best procedure* for $\succ$ when $c(A)$ is the second-greatest element of $A$ under $\succ$ for every $A$ with at least two elements (on a singleton a choice function has no freedom: $c(\{x\}) = x$). The [rationalization number](rationalization-number.md) of such a $c$ is $r(c) = \lceil \log_2 N \rceil$.

## Proof sketch

*Upper bound.* Let $n = \lceil \log_2 N \rceil \ge 1$ and give each $x \in X$ the number $m(x) \in \{0, \dots, N - 1\}$ of elements above it in $\succ$, written with $n$ binary digits. For each of the $n$ digits take the order that puts the elements with that digit equal to $1$ above those with that digit equal to $0$ and agrees with $\succ$ inside each of the two groups. Let $A$ have at least two elements, with greatest element $t$ under $\succ$ and $c(A) = s$. Since $m(t) < m(s)$, some digit is $1$ for $s$ and $0$ for $t$. In the order of that digit $s$ is above $t$, and above every other element of $A$, because $s$ is above these in $\succ$ and is in the upper group. On a singleton every order works.

*Another way to the upper bound (after the source).* For $N = 2^n$ use induction on $n$; for $n = 1$ the order opposite to $\succ$ suffices. For $n \ge 2$ split $X$ into its $2^{n-1}$ best and $2^{n-1}$ worst elements, combine $(n-1)$-order rationalizations of the two halves into $n - 1$ orders and add one more order. For general $N$, embed $(X, \succ)$ in a strictly linearly ordered set of $2^{\lceil \log_2 N \rceil}$ elements; the second-best procedure there restricts to the one on $X$, and so does any of its rationalizations.

*Lower bound.* Let $K$ orders rationalize $c$. For $x \in X$ let $S(x)$ be the set of those among the $K$ orders in which $x$ is above every element that is below $x$ in $\succ$. Let $y$ be below $x$ in $\succ$, and let $A$ consist of $x$, $y$ and the elements below $y$. Then $c(A) = y$, so in one of the orders $y$ is the greatest element of $A$. This order is in $S(y)$ and not in $S(x)$. So the sets $S(x)$ are pairwise distinct, and $N \le 2^K$. The source proves the lower bound in Section 3.1 too.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 3.1, definition of the second-best procedure, Proposition 3 ("$r(c) = \log_2 N$, rounded off to the higher integer") and its proof. The page imposes the procedure on menus with at least two elements, the menus that have a second-best element.
