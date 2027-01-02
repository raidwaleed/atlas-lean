# Local differentiability of interior demand at a unique regular optimum

Let $n\ge1$ and $k\ge2$ be integers, and let $u:\mathbb{R}^n_+\to\mathbb{R}$ be a continuous utility function on the bundles with nonnegative coordinates. For a price vector $p\in\mathbb{R}^n_{++}$ (all coordinates strictly positive) and wealth $w>0$, let

$$
B(p,w)=\{x\in\mathbb{R}^n_+ : p\cdot x\le w\}
$$

be the [budget set](../budget-sets/nonneg-budget-set.md); a [Marshallian demand](../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md) at $(p,w)$ is a maximizer of $u$ on $B(p,w)$. Let $p^0\in\mathbb{R}^n_{++}$ and $w^0>0$, and suppose that:

- there is exactly one Marshallian demand $x^0$ at $(p^0,w^0)$, and all its coordinates are strictly positive;
- $u$ is of class $C^k$ on an open neighbourhood of $x^0$ in $\mathbb{R}^n_{++}$, and $\nabla u(x^0)\ne0$;
- $v^{\top}\nabla^2u(x^0)\,v<0$ for every $v\in\mathbb{R}^n$ with $v\ne0$ and $p^0\cdot v=0$.

Then there is an open neighbourhood $O$ of $(p^0,w^0)$ in $\mathbb{R}^n_{++}\times(0,\infty)$ such that for every $(p,w)\in O$ there is exactly one Marshallian demand $x(p,w)$ at $(p,w)$, all its coordinates are strictly positive, and the map $(p,w)\mapsto x(p,w)$ is of class $C^{k-1}$ on $O$.

## Remarks

[Barten's fundamental matrix equation](../demand-duality-and-comparative-statics/demand-systems-and-integrability/barten-fundamental-matrix-equation.md) gives the derivatives of demand. It assumes that near the given prices and wealth there are a demand and a multiplier that satisfy the first-order conditions and are continuous at the given point. The page here derives the existence, uniqueness and differentiability of demand near that point from conditions at the single optimum $x^0$, the smoothness of $u$ near it and the continuity of $u$.

## Expansion

At $x^0$ the first-order conditions $\nabla u(x)=\lambda p$ and $p\cdot x=w$ hold with some $\lambda>0$. The third assumption makes their derivative in $(x,\lambda)$ invertible, so by the implicit function theorem they have, for $(p,w)$ near $(p^0,w^0)$, exactly one solution near $(x^0,\lambda)$, and it is a $C^{k-1}$ function of $(p,w)$. The budget sets at nearby prices and wealth lie in one bounded set, and every limit of maximizers, as $(p,w)$ tends to $(p^0,w^0)$, is a maximizer on $B(p^0,w^0)$. As $x^0$ is the only one, this shows that for $(p,w)$ near $(p^0,w^0)$ every maximizer of $u$ on $B(p,w)$ is near $x^0$; it therefore satisfies the first-order conditions and is that solution. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Mas-Colell, Whinston and Green for the differentiability of Walrasian demand, compare the statement with it and give the place.

## Depends on

- [Budget set of nonnegative bundles](../budget-sets/nonneg-budget-set.md)
- [Utility-maximizing (Marshallian) demand](../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Existence of Marshallian demand for continuous utility](exists-is-marshallian-demand.md)

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995 (not read; unverified).
