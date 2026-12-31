# The t-operation and t-maximal ideals of a domain

Let $D$ be an integral domain with field of fractions $K$. For a nonzero [fractional ideal](../../cluster-algebras/divisor-class-groups-of-krull-cluster-algebras/krull-domain.md) $I$ of $D$ let $I^{-1} = \{z \in K : zI \subseteq D\}$, let $I_v = (I^{-1})^{-1}$ be its divisorial closure, and let

$$I_t = \bigcup_J J_v,$$

where $J$ runs over the nonzero finitely generated $D$-submodules of $I$.

1. The map $I \mapsto I_t$ is a [star operation](star-operations.md) on $D$. One has $I_t \subseteq I_v$, with equality if $I$ is finitely generated.
2. A nonzero ideal $I$ of $D$ is called a $t$-ideal if $I_t = I$, and a $t$-maximal ideal if it is maximal among the $t$-ideals different from $D$. Every $t$-ideal different from $D$ is contained in a $t$-maximal ideal, and every $t$-maximal ideal is a prime ideal.
3. Inside $K$,

    $$D = \bigcap_{P} D_P,$$

    where $P$ runs over the $t$-maximal ideals of $D$ and $D_P$ is the localization of $D$ at $P$. If $D$ is a field, there is no $t$-maximal ideal, and the intersection is read as $K$.

## Expansion

The modules $J_v$ form a directed family and are contained in $I_v$, so their union $I_t$ is a nonzero fractional ideal, and the conditions for a star operation follow from those for $I \mapsto I_v$. The union of a nonempty chain of $t$-ideals different from $D$ is again one, because a finitely generated ideal in the union lies in a member of the chain. So, given a $t$-ideal $I$ different from $D$, Zorn's lemma for the $t$-ideals different from $D$ that contain $I$ gives a $t$-maximal ideal that contains $I$. Let $P$ be $t$-maximal, $a, b \in D$, $ab \in P$ and $a \notin P$. Then $(P + aD)_t = D$, so $b \in (bP + abD)_t \subseteq P$ if $b \ne 0$. If $x \in K$ is not in $D$, the ideal $\{d \in D : dx \in D\}$ is the intersection of $D$ and $x^{-1} D$. It is divisorial and different from $D$, so it is contained in a $t$-maximal ideal $P$, and $x \notin D_P$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gilmer's book and in Griffin's article for the $t$-operation and the maximal $t$-ideals, compare the statement with them and give the places.

## Depends on

- [Star operations on the fractional ideals of a domain](star-operations.md)
- [Krull domains and divisorial multiplication](../../cluster-algebras/divisor-class-groups-of-krull-cluster-algebras/krull-domain.md)
- [Localization at a prime ideal](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Proof depends on

- [Star operations on the fractional ideals of a domain](star-operations.md)

## Sources

- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
- M. Griffin, Some results on v-multiplication rings, *Canadian Journal of Mathematics* 19 (1967), 710–722 (not read; unverified).
