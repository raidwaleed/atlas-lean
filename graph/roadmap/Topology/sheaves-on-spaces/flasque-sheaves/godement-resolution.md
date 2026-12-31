# Godement resolution of a sheaf of abelian groups

Let $X$ be a topological space. For a sheaf $K$ of abelian groups on $X$ let $\mathcal{G}(K)$ be its [Godement sheaf](godement-sheaf.md), whose group of sections over an open set $U$ is the product $\prod_{x \in U} K_x$ of the stalks, and let $K \to \mathcal{G}(K)$ be the map that sends a section to the family of its germs. The sheaf $\mathcal{G}(K)$ is the product, over the points $x$ of $X$, of the [skyscraper sheaves](../skyscraper-sheaves/the-skyscraper-sheaf-at-a-point.md) at $x$ with value $K_x$.

Let $F$ be a sheaf of abelian groups on $X$. Put $K^0 = F$ and, for $n \ge 0$, let $K^{n+1}$ be the cokernel of $K^n \to \mathcal{G}(K^n)$ in the category of sheaves of abelian groups. Let $C^n = \mathcal{G}(K^n)$, and let $d^n\colon C^n \to C^{n+1}$ be the composite of the projection $C^n \to K^{n+1}$ and the map $K^{n+1} \to \mathcal{G}(K^{n+1})$. Then the sequence of sheaves

$$0 \to F \to C^0 \xrightarrow{d^0} C^1 \xrightarrow{d^1} C^2 \to \cdots$$

is exact and every sheaf $C^n$ is flasque. Moreover, $H^q(X, F)$ is isomorphic to the $q$-th cohomology group of the complex of global sections $C^0(X) \to C^1(X) \to C^2(X) \to \cdots$, for every $q \ge 0$.

## Expansion

For every $n$ the sequence $0 \to K^n \to C^n \to K^{n+1} \to 0$ is exact, and these short exact sequences fit together to the long one. A family of germs over an open set extends by zero to a larger open set, so $C^n$ is flasque, hence acyclic, and an acyclic resolution computes the cohomology. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Godement's book for the canonical flasque resolution of a sheaf, compare the statement with it and give the place.

## Depends on

- [Godement Sheaf](godement-sheaf.md)
- [Godement Stage](godement-stage.md)
- [The skyscraper sheaf at a point](../skyscraper-sheaves/the-skyscraper-sheaf-at-a-point.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)

## Proof depends on

- [Godement Complex short Exact](godement-complex-short-exact.md)
- [The Godement sheaf is flasque](godement-sheaf-is-flasque.md)
- [Flasque sheaves are acyclic](subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Global sections of an acyclic sheaf resolution](../direct-and-inverse-images-of-sheaves/sections-of-an-acyclic-sheaf-resolution.md)

## Sources

- R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958 (not read; unverified).
