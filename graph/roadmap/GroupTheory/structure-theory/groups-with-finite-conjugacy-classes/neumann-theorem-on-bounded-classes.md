# Neumann's theorem on conjugacy classes of bounded size

For a group $G$, finite or infinite, the following two conditions are equivalent.

1. There is an integer $n \ge 1$ such that for every $x \in G$ the conjugacy class $\{gxg^{-1} : g \in G\}$ of $x$ has at most $n$ elements.
2. The [commutator subgroup](../../commutators-and-engel-conditions/commutator-subgroup.md) $[G, G]$ is finite.

## Expansion

Write $[g, h] = ghg^{-1}h^{-1}$. Since $gxg^{-1} = [g, x]x$, a conjugacy class has at most as many elements as $[G, G]$. Conversely, suppose that the class sizes are bounded, and choose $a \in G$ whose class has the largest possible size. Let $a_i = x_i a x_i^{-1}$, for $1 \le i \le m$, be the different conjugates of $a$, and let $U$ be the subgroup of the elements that commute with all $x_i$. It has finite index. For $u \in U$ the elements $x_i (ua) x_i^{-1} = u a_i$ are $m$ different conjugates of $ua$, so they are all its conjugates. So for each $g \in G$ there are indices $i$ and $j$ with $g(ua)g^{-1} = u a_i$ and $gag^{-1} = a_j$, and therefore $gug^{-1} = u a_i a_j^{-1}$. This shows that the commutators $[g, u] = u (a_i a_j^{-1}) u^{-1}$ with $g \in G$ and $u \in U$ form a finite set, because every element of $G$ has only finitely many conjugates. For a fixed $y$ the commutators $[g, y] = (gyg^{-1}) y^{-1}$ form a finite set too, and so do all their conjugates. The identity $[g, uy] = [g, u] \, u [g, y] u^{-1}$, with $y$ in a finite set of representatives for the cosets $Uy$, shows that $G$ has only finitely many commutators. Then $[G, G]$ is finite. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Neumann's article for the theorem on groups whose classes have bounded size, compare the statement with it and give the place.

## Depends on

- [Group](../../group-basics/group.md)
- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Finitely many commutators give a finite derived subgroup](../../sylow-and-hall-subgroups/transfer-and-normal-p-complements/finitely-many-commutators-give-a-finite-derived-subgroup.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md), for the action by conjugation
- [Centralizer of a subset of a group](../../conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)

## Related topics

- [Schur's theorem on finite central quotients](../../sylow-and-hall-subgroups/transfer-and-normal-p-complements/schur-finite-central-quotient.md)

## Sources

- B. H. Neumann, *Groups covered by permutable subsets*, Journal of the London Mathematical Society 29 (1954), 236–248 (not read; unverified).
- Derek J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics 80, Springer-Verlag, second edition, 1996 (not read; unverified).
