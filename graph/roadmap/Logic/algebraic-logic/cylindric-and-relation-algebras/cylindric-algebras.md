# Cylindric algebras

Let $\alpha$ be an ordinal, finite or infinite. A *cylindric algebra of dimension $\alpha$* is an algebra

$$(A, +, \cdot, -, 0, 1, c_\kappa, d_{\kappa\lambda})_{\kappa, \lambda < \alpha}$$

in which $(A, +, \cdot, -, 0, 1)$ is a [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md) with join $+$, meet $\cdot$, complement $-$, least element $0$ and greatest element $1$, each $c_\kappa$ is a map from $A$ to $A$, called a *cylindrification*, and each $d_{\kappa\lambda}$ is an element of $A$, called a *diagonal element*, such that the following hold for all $x, y \in A$ and all $\kappa, \lambda, \mu < \alpha$, where $\le$ is the order of the Boolean algebra:

1. $c_\kappa 0 = 0$;
2. $x \le c_\kappa x$;
3. $c_\kappa (x \cdot c_\kappa y) = c_\kappa x \cdot c_\kappa y$;
4. $c_\kappa c_\lambda x = c_\lambda c_\kappa x$;
5. $d_{\kappa\kappa} = 1$;
6. if $\kappa \ne \lambda$ and $\kappa \ne \mu$, then $d_{\lambda\mu} = c_\kappa (d_{\lambda\kappa} \cdot d_{\kappa\mu})$;
7. if $\kappa \ne \lambda$, then $c_\kappa (d_{\kappa\lambda} \cdot x) \cdot c_\kappa (d_{\kappa\lambda} \cdot -x) = 0$.

## Expansion

- Source-check: look in the first volume of the book of Henkin, Monk and Tarski for the definition of a cylindric algebra, compare the seven conditions with it one by one and give the place.

## Depends on

- [Boolean algebra](../../../Order/lattices-boolean-algebras/boolean-and-heyting-algebras/boolean-algebra.md)

## Proof depends on

None.

## Related topics

- [Diagonal-free cylindric algebras](../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/diagonal-free-cylindric-algebras.md)

## Sources

- L. Henkin, J. D. Monk and A. Tarski, *Cylindric Algebras, Part I*, North-Holland, 1971 (not read; unverified).
