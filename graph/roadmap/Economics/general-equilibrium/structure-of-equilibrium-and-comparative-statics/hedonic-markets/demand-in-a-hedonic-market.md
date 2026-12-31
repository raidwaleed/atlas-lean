# Demand in a hedonic market

In a [hedonic market](hedonic-market.md) with consumer types $X$, consumer utility $u$ and qualities $Z_0$, let $Z=Z_0\cup\{\emptyset_d,\emptyset_s\}$, where $\emptyset_d$ (a consumer stays out) and $\emptyset_s$ (a producer stays out) are two different points outside $Z_0$. Put $u(x, \emptyset_d) = 0$ and $u(x, \emptyset_s) = -1$ for every $x \in X$. Let $p : Z \to \mathbb{R}$ be a [price system](price-system-demand-and-supply.md). For $x \in X$, consumers of type $x$ *demand* the set

$$
D(x) = \operatorname{arg\,max}_{z \in Z} \bigl(u(x, z) - p(z)\bigr)
$$

of all $z \in Z$ such that $u(x, z') - p(z') \le u(x, z) - p(z)$ for every $z' \in Z$.

See [Supply in a hedonic market](supply-in-a-hedonic-market.md) for the choices of producers, and [Demand distributions in a hedonic market](demand-and-supply-distributions.md) for measures carried by the graph of $D$.

## Sources

- I. Ekeland, "Existence, uniqueness and efficiency of equilibrium in hedonic markets with multidimensional types", *Economic Theory* 42:275–315, 2010, <https://doi.org/10.1007/s00199-008-0427-8>: Section 2.3, Definition 3, with the extensions (1) and (3) of Section 2.2.
