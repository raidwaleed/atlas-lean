# A counterexample to the central extension assertion without periodicity

Some group $M$ satisfying `IsMonsterFirstKind` is not isomorphic to $E / C$ for any
torsion-free group $E$ and cyclic subgroup $C$ of its center.

Here `IsMonsterFirstKind` requires $M$ to be infinite and to contain an element $a$ whose
order is neither one nor two. For every such $a$ and every proper subgroup $H$ of $M$,
some $g \notin H$ must make $a$ and $g^{-1}ag$ generate $M$. Elements of infinite order
count because `orderOf` returns zero for them. No periodicity is assumed.

The group of binary prefix permutations used here contains elements of infinite order.
This counterexample concerns only `IsMonsterFirstKind` as defined here. It does not
resolve Kourovka Problem 14.104 or its periodic version.

## Remarks

The source's claims beyond the statement above. The Kourovka Archive records a negative answer by A. I. Sozutov: if a torsion-free group $E$
has a central cyclic subgroup $C$ with $E / C \cong M$, then every finite subgroup of $M$ is
cyclic, and some monsters of the first kind have non-cyclic finite subgroups.

## Sources

- E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026), Archive of Solved Problems, Problem 14.104 (V. P. Shunkov); resolution: A. I. Sozutov,
letter of 20 November 2001, Kourovka Archive, Problem 14.104: such an extension forces every finite
subgroup of the monster to be cyclic, ruling out this extension for some monsters.
