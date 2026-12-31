# Supply distributions in a hedonic market

In a [hedonic market](hedonic-market.md) with producer types $Y$, distribution $\nu$ of producer types and qualities $Z_0$, let $Z=Z_0\cup\{\emptyset_d,\emptyset_s\}$, where $\emptyset_d$ (a consumer stays out) and $\emptyset_s$ (a producer stays out) are two different points outside $Z_0$. Let $p$ be a [price system](price-system-demand-and-supply.md), and for $y \in Y$ let $S(y) \subseteq Z$ be the [supply](supply-in-a-hedonic-market.md) of producers of type $y$ at $p$. A *supply distribution* for $p$ is a nonnegative measure $\beta$ on the Borel sets of $Y \times Z$ that has these two properties:

- It is carried by the graph of $S$: the set of pairs $(y, z) \in Y \times Z$ with $z \notin S(y)$ has $\beta$-measure $0$.
- Its marginal on $Y$ is $\nu$: $\beta(B \times Z) = \nu(B)$ for every Borel set $B \subseteq Y$.

See [Demand distributions in a hedonic market](demand-and-supply-distributions.md) for the consumers, and [Equilibrium of a hedonic market](hedonic-market-and-equilibrium.md) for the equilibria defined with both.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 3.1, Definition 8.
