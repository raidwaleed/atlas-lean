# A bottom-up pass computes the largest welfare-maximizing set of multicast receivers

Take a [multicast cost-sharing problem](multicast-cost-sharing-problem.md) and reported values $u=(u_j)_j$ with $u_j\ge0$. Let $R^*(u)$ be the largest welfare-maximizing set of receivers, as in [The marginal-cost multicast mechanism is efficient and strategyproof](the-marginal-cost-multicast-mechanism-is-efficient-and-strategyproof.md). Consider the finite tree that consists of the root and of the paths from the root to the receivers.

For each vertex $v$ of this tree other than the root, define $w(v)$, going from the leaves towards the root: $w(v)$ is the sum of the reported values of the receivers at $v$, plus the sum of the $w(x)$ with $w(x)\ge0$ over the children $x$ of $v$, minus the cost of the link above $v$.

**Statement.** $R^*(u)$ consists of the receivers $j$ such that $w(v)\ge0$ for every vertex $v$ other than the root on the path from the root to $j$. All receivers at the root belong to it.

So one pass over the tree computes $R^*(u)$: it keeps the subtree at a vertex $v$ if and only if $w(v)\ge0$. Keeping the subtrees with $w(v)=0$ gives the largest welfare-maximizing set.

The statement in this form is derived here.

## Depends on

- [Multicast cost-sharing problem](multicast-cost-sharing-problem.md)
- [The marginal-cost multicast mechanism is efficient and strategyproof](the-marginal-cost-multicast-mechanism-is-efficient-and-strategyproof.md), for net welfare and the largest welfare-maximizing set

## Proof depends on

None.

## Expansion

- Compare the statement with the source: its form of the pass, and how it treats subtrees of welfare $0$.

## Sources

- Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast Transmissions", Journal of Computer and System Sciences, 2001 (not read; unverified).
