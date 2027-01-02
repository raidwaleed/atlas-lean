# Injective reductions to nonhalting on input zero

Let [$H$](turing-reducibility/halting-set.md) consist of the natural numbers coding partial recursive functions that halt on input $0$, and put $N=\mathbb N\setminus H$. For a predicate $P$ on $\mathbb N$ the following are equivalent:

1. $P\in$ [$\Pi_1$](arithmetical-hierarchy/is-pi.md) in the arithmetical hierarchy.
2. There is a total computable injection $u:\mathbb N\to\mathbb N$ such that $P(n)$ holds exactly when $u(n)\in N$.

In particular $N$ belongs to $\Pi_1$ but is not recursively enumerable. The target tests a code on input zero, not on its own code number.

## Proof sketch

(derived here from the prerequisites; not the source's proof) Complement both sides of the reduction without taking an inverse of the reducing map.

## Sources

The proof uses the characterization of $\Sigma_1$ by recursive enumerability, the recursive enumerability and one-one completeness of $H$, and the fact that $N$ cannot many-one reduce to $H$.
