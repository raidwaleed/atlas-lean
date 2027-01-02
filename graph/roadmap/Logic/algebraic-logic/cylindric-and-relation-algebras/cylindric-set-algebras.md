# Cylindric set algebras

Let $\alpha$ be an ordinal, finite or infinite, and let $U$ be a nonempty set. Let $U^\alpha$ be the set of all sequences $s = (s_\kappa)_{\kappa < \alpha}$ of elements of $U$; for $\alpha = 0$ it has exactly one element, the empty sequence. For $X \subseteq U^\alpha$ and $\kappa, \lambda < \alpha$ put

$$C_\kappa X = \{ s \in U^\alpha : \text{there is } t \in X \text{ with } t_\mu = s_\mu \text{ for all } \mu < \alpha \text{ with } \mu \ne \kappa \}, \qquad D_{\kappa\lambda} = \{ s \in U^\alpha : s_\kappa = s_\lambda \}.$$

Then the set of all subsets of $U^\alpha$, with union, intersection, complement in $U^\alpha$, the elements $\emptyset$ and $U^\alpha$, the maps $C_\kappa$ and the elements $D_{\kappa\lambda}$, is a [cylindric algebra of dimension $\alpha$](cylindric-algebras.md). It is called the *full cylindric set algebra* of dimension $\alpha$ with base $U$.

Each family of subsets of $U^\alpha$ that contains $\emptyset$, $U^\alpha$ and all $D_{\kappa\lambda}$ and is closed under these operations is called a *cylindric set algebra* of dimension $\alpha$ with base $U$. It is also a cylindric algebra of dimension $\alpha$, since the conditions in the definition are equations.

## Expansion

One checks the seven conditions in the definition of a cylindric algebra. For example, let $\kappa \ne \lambda$, and suppose that $s$ lies in $C_\kappa (D_{\kappa\lambda} \cap X)$ and in $C_\kappa (D_{\kappa\lambda} \setminus X)$. Then there are sequences $t \in X$ and $t' \notin X$ that agree with $s$ outside $\kappa$ and have $s_\lambda$ as their entry at $\kappa$. So $t = t'$, a contradiction, and the intersection of the two sets is empty. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of the book of Henkin, Monk and Tarski for the full cylindric set algebra with a given base, compare the statement with it, in particular whether the base may be empty, and give the place.

## Depends on

- [Cylindric algebras](cylindric-algebras.md)

## Proof depends on

None.

## Related topics

- [Representable diagonal-free cylindric algebras](../../modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/representable-diagonal-free-cylindric-algebras.md)

## Sources

- L. Henkin, J. D. Monk and A. Tarski, *Cylindric Algebras, Part I*, North-Holland, 1971 (not read; unverified).
