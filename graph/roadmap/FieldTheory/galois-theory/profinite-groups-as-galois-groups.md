# Profinite groups as Galois groups

Let $G$ be a profinite group, that is, a compact Hausdorff topological group in which the open normal subgroups form a basis of the neighbourhoods of the identity, and let $K$ be a field. Then there are a field $F$ that contains $K$ and a Galois extension $E$ of $F$, that is, an algebraic extension that is normal and separable, such that $G$ is isomorphic as a topological group to $\operatorname{Gal}(E/F)$ with the Krull topology, in which the subgroups that fix a finite extension of $F$ in $E$ form a basis of the neighbourhoods of the identity.

Every finite group with the discrete topology is a profinite group. If $G$ is finite, then the extension $E/F$ is finite, of degree $|G|$.

## Expansion

Let $E$ be the field of rational functions over $K$ in the variables $x_c$, one for each coset $c = gU$ of each open normal subgroup $U$ of $G$. Let $G$ act on $E$ over $K$ by $h \cdot x_{gU} = x_{hgU}$, and let $F$ be the fixed field. The element $h$ fixes $x_{gU}$ exactly if $h \in U$. An element of $E$ involves only finitely many variables, so it is fixed by an open subgroup of $G$ and its orbit is finite. The product of the $X - b$ over the elements $b$ of the orbit of $a \in E$ is a separable polynomial over $F$ that has the root $a$ and splits over $E$. So $E/F$ is a Galois extension. The homomorphism from $G$ to $\operatorname{Gal}(E/F)$ is continuous, because the elements of a finite extension of $F$ in $E$ have a common open subgroup that fixes them. It is injective, because the intersection of the open normal subgroups of $G$ is trivial. Its image is compact, hence closed, and has the fixed field $F$. So the image is the whole group $\operatorname{Gal}(E/F)$. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Waterhouse's article for the theorem on profinite groups, compare the statement with it and give the place.

## Depends on

- [Field](../../Algebra/rings-and-fields/field.md)
- [Separable extension](../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Normal field extension](finite-galois-extensions/galois-correspondence-and-fixed-fields/normal-field-extension.md)

## Proof depends on

- [Fixed subfield of a monoid action](finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [The closure of a Galois subgroup is the fixing group of its fixed field](infinite-galois-theory-and-absolute-galois-groups/topological-closure-eq-fixing-subgroup-f.md)
- [The continuous image of a compact space is compact](../../Topology/compactness/compact-image.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../Topology/compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)

## Related topics

- [Artin's degree formula for a fixed field](finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md)
- [Inverse Galois theory: core results](inverse-galois-theory/core-results.md), where the field $F$ is prescribed

## Sources

- W. C. Waterhouse, "Profinite groups are Galois groups", *Proceedings of the American Mathematical Society* 42 (1974), 639–640 (not read; unverified).
