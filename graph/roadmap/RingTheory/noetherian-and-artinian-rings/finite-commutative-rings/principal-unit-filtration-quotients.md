# Quotients of the principal unit filtration of a local ring

Let $R$ be a commutative local ring with identity, with maximal ideal $\mathfrak{m}$ and residue field $k = R/\mathfrak{m}$. For every integer $i \ge 1$ the set $1 + \mathfrak{m}^i$ is a subgroup of the group of units $R^\times$, and the map

$$
(1 + \mathfrak{m}^i)/(1 + \mathfrak{m}^{i+1}) \longrightarrow \mathfrak{m}^i/\mathfrak{m}^{i+1}, \qquad (1 + y)(1 + \mathfrak{m}^{i+1}) \longmapsto y + \mathfrak{m}^{i+1},
$$

is well defined and is an isomorphism from the quotient group onto the additive group of $\mathfrak{m}^i/\mathfrak{m}^{i+1}$, which is a vector space over $k$. In particular, if $R$ is finite and $k$ has $q$ elements, then the quotient group $(1 + \mathfrak{m}^i)/(1 + \mathfrak{m}^{i+1})$ has $q^{d}$ elements, where $d = \dim_k \mathfrak{m}^i/\mathfrak{m}^{i+1}$.

## Expansion

Every element of $1 + \mathfrak{m}$ is a unit, since it is not in $\mathfrak{m}$. For $y, z \in \mathfrak{m}^i$ one has $(1 + y)(1 + z) = 1 + (y + z + yz)$, and $yz$ lies in $\mathfrak{m}^{2i}$, which is contained in $\mathfrak{m}^{i+1}$ because $i \ge 1$. The inverse of $1 + y$ is $1 - y(1 + y)^{-1}$, which is again in $1 + \mathfrak{m}^i$. So $1 + y \mapsto y + \mathfrak{m}^{i+1}$ is a surjective homomorphism from $1 + \mathfrak{m}^i$ to the additive group of $\mathfrak{m}^i/\mathfrak{m}^{i+1}$, and its kernel is $1 + \mathfrak{m}^{i+1}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in McDonald's book for the filtration of the group of units of a finite local ring, compare the statement with it and give the place.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Principal units of a local ring](../../local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md)

## Proof depends on

- [Product of principal units modulo a higher power](../../local-rings/units-residues-dimension-and-depth-of-local-ring/coe-mul-sub-one-sub-mem-maximal-ideal-po.md)
- [Elements of powers of the maximal ideal as shifted principal units](../../local-rings/units-residues-dimension-and-depth-of-local-ring/exists-mem-principal-units-coe-sub-one-e.md)

## Related topics

- [Quotients of the unit filtration of a local field](../../ramification/ramification-groups-in-the-lower-numbering/quotients-of-the-unit-filtration.md), for discrete valuation rings
- [Units modulo the principal units of level one](../../ramification/ramification-groups-in-the-lower-numbering/units-quotient-principal-units-one-equiv.md)

## Sources

- B. R. McDonald, *Finite Rings with Identity*, Pure and Applied Mathematics 28, Marcel Dekker, 1974 (not read; unverified).
