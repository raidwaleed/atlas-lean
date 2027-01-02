# The mod p Bockstein homomorphism on singular cohomology

Let $p$ be a prime number and $X$ a topological space. For $n \ge 0$ let

$$\tilde\beta : H^n(X; \mathbb{Z}/p) \to H^{n+1}(X; \mathbb{Z}), \qquad \beta : H^n(X; \mathbb{Z}/p) \to H^{n+1}(X; \mathbb{Z}/p)$$

be the connecting homomorphisms in singular cohomology ([Bockstein homomorphisms](long-exact-bockstein-sequences.md)) of the two short exact sequences of coefficient groups

$$0 \to \mathbb{Z} \xrightarrow{\ p\ } \mathbb{Z} \to \mathbb{Z}/p \to 0, \qquad 0 \to \mathbb{Z}/p \to \mathbb{Z}/p^2 \to \mathbb{Z}/p \to 0,$$

where the first map of the second sequence sends the class of $k$ to the class of $pk$ and all maps onto $\mathbb{Z}/p$ are reductions modulo $p$. Let $\rho : H^n(X; \mathbb{Z}) \to H^n(X; \mathbb{Z}/p)$ be the reduction modulo $p$, for every $n$. Then

$$\beta = \rho \circ \tilde\beta, \qquad \beta \circ \beta = 0,$$

and, for the cup product of $H^*(X; \mathbb{Z}/p)$,

$$\beta(x \smile y) = \beta(x) \smile y + (-1)^m\, x \smile \beta(y) \qquad \text{for } x \in H^m(X; \mathbb{Z}/p),\ y \in H^n(X; \mathbb{Z}/p),\ m, n \ge 0.$$

## Expansion

Lift a cocycle $a$ with values in $\mathbb{Z}/p$ to an integral cochain $\tilde a$. Its coboundary is $p b$ for one integral cocycle $b$, whose class is $\tilde\beta([a])$. The reduction of $\tilde a$ modulo $p^2$ is a lift of $a$ to $\mathbb{Z}/p^2$, and its coboundary is $p b$ modulo $p^2$, the image of $b$ modulo $p$ under the map $k \mapsto pk$ from $\mathbb{Z}/p$ to $\mathbb{Z}/p^2$. This gives $\beta = \rho \circ \tilde\beta$. A class that is the reduction of an integral class has an integral cocycle as a lift, so $\tilde\beta \circ \rho = 0$ and $\beta \circ \beta = \rho \circ \tilde\beta \circ \rho \circ \tilde\beta = 0$. For the product, the cup product of integral lifts is an integral lift of the cup product, and the coboundary rule for cup products, divided by $p$, gives the formula. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Spanier and in the book of Steenrod and Epstein for the Bockstein homomorphism of the coefficients modulo $p$ and its value on cup products, compare the statement and the signs with it and give the place.

## Depends on

- [Singular cohomology with coefficients in an abelian group](../../singular-cohomology-coefficients.md)
- [The cup product in singular cohomology](../../cup-product.md)
- [Long exact Bockstein sequences in singular homology and cohomology](long-exact-bockstein-sequences.md), for the connecting homomorphisms

## Proof depends on

- [Singular chain complex functor](../../singular-chain-complex-functor.md), for the lifts of cochains

## Sources

- E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966 (not read; unverified).
- N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50, Princeton University Press, 1962 (not read; unverified).
