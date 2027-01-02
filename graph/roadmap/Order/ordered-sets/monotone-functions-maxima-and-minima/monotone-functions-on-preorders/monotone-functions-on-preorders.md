# Monotone functions on preorders

Between preorders, $f$ is monotone when for every $a,b$ the relation $a\le b$ implies $f(a)\le f(b)$.

## Remarks

The source's claims beyond the statement above. Let $(P, \le_P)$ and $(Q, \le_Q)$ be [partially ordered sets](../../preorders-partial-orders-and-bounds/partial-order.md). A monotone map $f\colon P \to Q$ is also called *order-preserving*: for all $x, y \in P$, $x \le_P y$ implies $f(x) \le_Q f(y)$ (Davey and Priestley).

## Sources

- Mathlib, [`Monotone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Monotone/Defs.lean#L62 "Monotone").
- B. A. Davey and H. A. Priestley, Introduction to Lattices and Order, 2nd edition, Cambridge University Press, 2002, for maps between partially ordered sets and the name *order-preserving*.
