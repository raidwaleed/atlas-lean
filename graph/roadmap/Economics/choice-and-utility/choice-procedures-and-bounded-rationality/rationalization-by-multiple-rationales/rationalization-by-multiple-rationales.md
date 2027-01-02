# Rationalization by multiple rationales

Let $X$ be a set and $\mathcal D$ a family of nonempty subsets of $X$, the *menus*. A *choice function* on $\mathcal D$ assigns to each $A \in \mathcal D$ a single element $c(A) \in A$. A finite family $(\succ_k)_{k=1}^{K}$ of [strict linear orders](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md) on $X$ is a *rationalization by multiple rationales* (RMR) of $c$ when for every $A \in \mathcal D$ there is some $k$ such that $c(A)$ is the $\succ_k$-greatest element of $A$, that is, $c(A) \succ_k x$ for every $x \in A$ with $x \ne c(A)$.

## Remarks

The source's claims beyond the statement above. For a nonempty finite set $X$ and the family $\mathcal P_X$ of all nonempty subsets of $X$, $c$ is called a *choice function on $X$*. For finite $X$ the least $K$ for which $c$ has an RMR with $K$ orders is the [rationalization number](rationalization-number.md) $r(c)$ of $c$.

## Sources

- G. Kalai, A. Rubinstein and R. Spiegler, "Rationalizing choice functions by multiple rationales", *Econometrica* 70(6) (2002), 2481–2488, <https://doi.org/10.1111/j.1468-0262.2002.00446.x>, Section 1 (definition of RMR). The source calls the orders "strict preference relations" with chosen elements "maximal"; the page reads them as strict linear orders with greatest elements, as the source does throughout. A family of menus other than $\mathcal P_X$ is the variant that the source uses for its median procedure in Section 3.2.
