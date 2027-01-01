# Existence of approximate empirical risk minimizers on all samples

Let $C$ be a nonempty hypothesis class and $Z$ a measurable space of
examples. Let $\ell$ be a real loss with $\ell(h,z)\ge 0$ for $h\in C$
and $z\in Z$, and write $L_S(h)$ for the [empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md) of $h$ on $S$.

For every integer $m\ge 1$ and real $\eta>0$ there exists a map
$A\colon Z^m\to C$ such that

$$
L_S(A(S))\le L_S(h)+\eta
\qquad\text{for all }S\in Z^m\text{ and }h\in C.
$$

The same map works for all distributions. No measurability of $A$ or
attainment of the empirical risk infimum is required.

## Proof sketch

Let $S\in Z^m$. By the [formula for the empirical risk](../empirical-risk-minimization/empirical-risk-eq-inv-mul-sum.md),
$L_S(h)\ge 0$ for every $h\in C$. So the set of the values $L_S(h)$, $h\in C$, is nonempty and bounded below by $0$, and its
infimum is a real number, at least $0$ ([Lower bounds pass to the infimum](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/lower-bounds-pass-to-the-infimum.md)).
Since $\eta>0$, some $g\in C$ has $L_S(g)\le\inf_{h\in C}L_S(h)+\eta$, also when no $g\in C$ attains the infimum. Choose
such a $g$ for every $S$ and call it $A(S)$.

## Sources

The result is derived here from the linked empirical risk definition.
