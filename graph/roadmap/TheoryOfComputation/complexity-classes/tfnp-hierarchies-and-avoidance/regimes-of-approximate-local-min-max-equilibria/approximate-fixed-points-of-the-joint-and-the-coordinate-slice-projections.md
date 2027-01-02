# Approximate fixed points of the joint and the coordinate-slice projections in gradient descent-ascent

Fix a polynomial $p$. An *instance for $p$* consists of

- positive integers $d_1$, $d_2$, $G$, $L$ and $m$, all written in unary;
- finitely many affine inequalities on $\mathbb{R}^{d_1}\times\mathbb{R}^{d_2}$ with rational coefficients, written in binary;
- a program that computes, at every rational point of $[0,1]^{d_1}\times[0,1]^{d_2}$, the value of a real function $f$ on this cube and its gradient, all of them rational, in time at most $p(\ell)$, where $\ell$ is the length of the instance plus the length of the point.

An instance is admitted only if the set $K$ of the points of the cube that satisfy the inequalities is nonempty, and if $f$ is differentiable on the cube, at boundary points relative to it, and $G$-Lipschitz with an $L$-Lipschitz gradient. Let $\alpha=1/m$, and let $F$, $K(y)$ and $K(x)$ be as on the page on [approximate local min-max equilibria](../continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md). Consider two search problems, whose solutions have rational coordinates:

1. find $(x,y)\in K$ with $\|(x,y)-F(x,y)\|\le\alpha$;
2. find $(x,y)\in K$ with $\|x-\Pi_{K(y)}(x-\nabla_xf(x,y))\|\le\alpha$ and $\|y-\Pi_{K(x)}(y+\nabla_yf(x,y))\|\le\alpha$.

The two problems are computationally equivalent: for every polynomial $p$ there is a polynomial $q$ such that each of the two problems for $p$ reduces in polynomial time to the other one for $q$. A reduction may change the instance, $m$ included.

## Depends on

- [Approximate local min-max equilibria over a polytope](../continuous-local-search-and-gradient-descent/approximate-local-min-max-equilibrium.md)

## Proof depends on

None.

## Expansion

- Compare with the source (Definition 3.8 and the proof of Theorem 5.2): the two residuals, the model in which $f$ is given, the bounds on the parameters, and how each reduction changes the tolerance. That $K$ is nonempty and the encoding of the instances are added here.
- For the reduction of the first problem to the second, find sources for three known results: approximate fixed points of polynomial-time computable maps from a nonempty rational polytope to itself that have a Lipschitz bound given in unary can be found in $\mathsf{PPAD}$ at inverse-polynomial tolerance (the joint map $F$ has the bound $1+L$); approximate equilibria of polymatrix games with two actions for each player and payoffs in $[0, 1]$ for each pair of players are $\mathsf{PPAD}$-hard to find at inverse-polynomial precision; and the Euclidean projection of a rational point onto a rational polytope can be computed in polynomial time.
- Write out how such a polymatrix game gives an instance of the second problem.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623 (not read; unverified).
