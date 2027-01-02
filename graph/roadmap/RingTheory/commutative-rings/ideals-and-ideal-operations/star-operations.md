# Star operations on the fractional ideals of a domain

Let $D$ be an integral domain with field of fractions $K$. A fractional ideal of $D$ is a $D$-submodule $I$ of $K$ with $dI \subseteq D$ for some nonzero $d \in D$. Let $F(D)$ be the set of the nonzero fractional ideals of $D$. A star operation on $D$ is a map $F(D) \to F(D)$, $I \mapsto I^*$, such that for all $I, J \in F(D)$ and all nonzero $a \in K$:

- $D^* = D$ and $(aI)^* = a I^*$;
- $I \subseteq I^*$, and $I \subseteq J$ implies $I^* \subseteq J^*$;
- $(I^*)^* = I^*$.

For $I \in F(D)$ let $I^{-1} = \{z \in K : zI \subseteq D\}$ and $I_v = (I^{-1})^{-1}$, the [divisorial closure](../../cluster-algebras/divisor-class-groups-of-krull-cluster-algebras/krull-domain.md) of $I$. Then $I \mapsto I_v$ is a star operation on $D$, and for every star operation $I \mapsto I^*$ on $D$ and all $I, J \in F(D)$

$$I^* \subseteq I_v, \qquad (IJ)^* = (I^* J)^* = (I^* J^*)^*, \qquad (I + J)^* = (I^* + J^*)^*, \qquad (I^* \cap J^*)^* = I^* \cap J^*.$$

## Expansion

The fractional ideal $I_v$ is the intersection of all $xD$, with $x \in K$ nonzero, that contain $I$. From this description the three conditions for $I \mapsto I_v$ follow. If $I \subseteq xD$, then $I^* \subseteq (xD)^* = xD$, and this gives $I^* \subseteq I_v$. For every nonzero $b \in J$ one has $b I^* = (bI)^* \subseteq (IJ)^*$, so $I^* J \subseteq (IJ)^*$. This gives the formulas for the product. The formulas for the sum and the intersection follow from the second and the third condition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gilmer's book for the definition of a star operation and its first properties, compare the statement with it and give the place.

## Depends on

- [Krull domains and divisorial multiplication](../../cluster-algebras/divisor-class-groups-of-krull-cluster-algebras/krull-domain.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)

## Proof depends on

None.

## Sources

- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
- W. Krull, *Idealtheorie*, Springer, 1935 (not read; unverified).
