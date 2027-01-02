# The central extension assertion without a periodicity hypothesis

The assertion is that every group $M$ satisfying `IsMonsterFirstKind` is isomorphic to
$E / C$ for some torsion-free group $E$ and some cyclic subgroup $C$ of its center.

Here `IsMonsterFirstKind` requires $M$ to be infinite and to contain an element $a$ whose
order is neither one nor two. For every such $a$ and every proper subgroup $H$ of $M$,
some $g \notin H$ must make $a$ and $g^{-1}ag$ generate $M$. Elements of infinite order
count because `orderOf` returns zero for them. No periodicity is assumed.
