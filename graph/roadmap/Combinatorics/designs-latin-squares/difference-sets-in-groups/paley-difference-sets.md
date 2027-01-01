# Paley difference sets

Let $F$ be a finite field with $q$ elements, where $q \equiv 3 \pmod 4$, and let $D$ be the set of the squares of the nonzero elements of $F$. Then $D$ is a [$(v, k, \lambda)$ difference set](../../additive-combinatorics/sidon-sets-difference-sets/difference-set-multiplier-conjecture/is-difference-set.md) in the additive group of $F$ with

$$v = q, \qquad k = \frac{q - 1}{2}, \qquad \lambda = \frac{q - 3}{4}.$$

That is, $D$ has $(q-1)/2$ elements, and for every $g \in F$ with $g \ne 0$ there are exactly $(q-3)/4$ ordered pairs $(d, e)$ of elements of $D$ with $g = d - e$. For $q = 3$ this means that $D = \{1\}$ and $\lambda = 0$.

## Expansion

The set $D$ is a subgroup of index $2$ in the multiplicative group of $F$, which is cyclic of order $q - 1$. As $(q-1)/2$ is odd, $D$ has no element of order $2$, so $-1$ is not in $D$, and every nonzero element of $F$ is either in $D$ or the negative of an element of $D$. For $g \ne 0$ let $N(g)$ be the number of the pairs $(d, e)$ of elements of $D$ with $g = d - e$. Multiplication of $d$ and $e$ by an element $s \in D$ shows that $N(sg) = N(g)$, and the exchange of $d$ and $e$ shows that $N(-g) = N(g)$. So $N(g)$ has the same value for all $g \ne 0$. There are $k(k-1)$ pairs with $d \ne e$, so this value is $k(k-1)/(q-1) = (q-3)/4$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Paley's article and in Stinson's book for the difference set of the nonzero squares, compare the statement with it and give the places.

## Depends on

- [Difference set](../../additive-combinatorics/sidon-sets-difference-sets/difference-set-multiplier-conjecture/is-difference-set.md), for the notion of a difference set

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the multiplicative group of $F$

## Related topics

- [Paley's first construction](../hadamard-matrices/paley-construction-of-hadamard-matrices.md)
- [Jacobsthal identities](../hadamard-matrices/jacobsthal-identities.md)

## Sources

- R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320 (not read; unverified).
- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
