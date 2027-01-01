# Exactness of the Ore localisation of modules

Let $R$ be an associative [ring with identity](../../../rings-and-fields/ring-with-identity.md), not necessarily commutative, and let $S \subseteq R$ be a subset with $1 \in S$ and $st \in S$ for all $s, t \in S$. Suppose that $S$ admits [left Ore data](../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/left-ore-structures-on-submonoids/left-ore-data-for-a-submonoid.md), that is:

- for all $r \in R$ and $s \in S$ there are $a \in R$ and $u \in S$ with $ur = as$;
- if $r \in R$ and $s \in S$ satisfy $rs = 0$, then $ur = 0$ for some $u \in S$.

Let $S^{-1}R$ be the ring of the left fractions $s^{-1}r$ with $s \in S$ and $r \in R$, regarded as a right $R$-module through the [numerator homomorphism](numerator-map.md) $R \to S^{-1}R$. For a unital left $R$-module $M$ let $S^{-1}M = S^{-1}R \otimes_R M$, which is a left $S^{-1}R$-module. Then:

1. every element of $S^{-1}M$ has the form $s^{-1} \otimes m$ with $s \in S$ and $m \in M$, and $s^{-1} \otimes m = 0$ if and only if $um = 0$ for some $u \in S$;
2. for every exact sequence $L \to M \to N$ of left $R$-modules the sequence $S^{-1}L \to S^{-1}M \to S^{-1}N$ is exact; in other words, $S^{-1}R$ is a flat right $R$-module.

## Expansion

Finitely many left fractions have a common denominator, and this gives the first half of claim 1. For the second half, consider for every $s \in S$ the homomorphism of right $R$-modules $R \to S^{-1}R$, $r \mapsto s^{-1}r$. If $a \in R$ and $as \in S$, then $s^{-1}r = (as)^{-1}(ar)$. The two conditions on $S$ show that in this way $S^{-1}R$ is a filtered colimit of copies of $R$, one for each $s \in S$, with the left multiplications by such elements $a$ as transition maps. Indeed, let an arrow $s \to t$ be given by an element $a \in R$ with $as = t$. The first condition gives a common target for two elements of $S$. If $as = bs = t$, the second condition applied to $(a - b)s = 0$ gives $u \in S$ with $ua = ub$, so the arrow $t \to ut$ makes the two arrows equal. The tensor product with $M$ commutes with colimits, so $1 \otimes m = 0$ holds in $S^{-1}M$ exactly when $am = 0$ for some $a \in S$. Since $s$ is invertible in $S^{-1}R$, the same condition describes when $s^{-1} \otimes m = 0$. For claim 2 it is enough, because the tensor product is right exact, to show that an injective homomorphism $L \to M$ stays injective. If the image of $s^{-1} \otimes l$ is $0$, then some $u \in S$ annihilates the image of $l$ in $M$, so $ul = 0$, and $s^{-1} \otimes l = 0$. If $0 \in S$, then $S^{-1}R = 0$, and both claims are trivial. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of McConnell and Robson and in that of Goodearl and Warfield for the localisation of modules at an Ore set and its exactness, compare the statement and the side of the modules with them and give the places.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Left Ore data for a submonoid](../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/left-ore-structures-on-submonoids/left-ore-data-for-a-submonoid.md)
- [The numerator homomorphism into a left Ore localization](numerator-map.md)
- [Module over a semiring](../../../modules/module.md)
- [Exactness of two consecutive linear maps](../../../modules/exactness-of-two-linear-maps.md)

## Proof depends on

- [Equality of left fractions for a monoid action](../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/left-ore-structures-on-submonoids/equality-of-left-fractions-for-a-monoid-action.md)

## Related topics

- [Left regular denominators make the numerator map injective](injective-numerator-map.md)

## Sources

- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, revised edition, Graduate Studies in Mathematics 30, American Mathematical Society, 2001 (not read; unverified).
- K. R. Goodearl and R. B. Warfield, Jr., *An Introduction to Noncommutative Noetherian Rings*, second edition, London Mathematical Society Student Texts 61, Cambridge University Press, 2004 (not read; unverified).
