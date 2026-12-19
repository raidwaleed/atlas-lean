# An undecidable word problem over a finite band despite decidable word problems in all maximal subgroups

There exists a finite band $S$ such that, for the biordered set $\mathcal E=\mathcal E(S)$ and $T=\mathrm{IG}(\mathcal E)$, both statements hold:

- Each maximal subgroup of $T$ has decidable word problem. For each such group one can decide whether a word in its finite generators and their inverses represents its identity.
- The word problem of $T$ is undecidable. No algorithm decides, given two nonempty words on the alphabet of idempotents of $S$, whether they represent the same element of $T$.

A band is a semigroup in which every element is idempotent. The maximal subgroups here are the Green $\mathcal H$-classes of idempotents of $T$, each with that idempotent as identity.

## Remarks

The source's claims beyond the statement above. Dolinka, Gray and Ruškuc give a positive result for regular elements. An element $x$ is regular if $xyx=x$ for some element $y$ of the same semigroup. Green's relations $\mathcal R$ and $\mathcal L$ compare principal right and left ideals, respectively (§2, p. 4). Here $E^*$ denotes all finite words over $E$, including the empty word.

- Given a finite biordered set $\mathcal E=(E,*)$ and a word $w\in E^*$, one can decide whether $w$ represents a regular element of $\mathrm{IG}(\mathcal E)$. If it does, the algorithm also finds $e,f\in E$ with $e\,\mathcal R\,w\,\mathcal L\,f$ in that semigroup (Theorem 3.7). The test in Theorem 3.6 looks for a factorization $w=uev$ with a letter $e$ and possibly empty words $u,v$ satisfying $ue\,\mathcal L\,e\,\mathcal R\,ev$.
- From $\mathcal E$ one can compute finite presentations of all the maximal subgroups. If each of them has solvable word problem, then for this $\mathcal E$ one can test whether two given words both represent regular elements and, if so, decide their equality in $\mathrm{IG}(\mathcal E)$ (Theorem 3.10).

## Depends on

- [Bands and the biordered set of idempotents](idempotent-biorder.md)
- [The free idempotent generated semigroup of a biordered set](free-idempotent-generated-semigroup.md)
- [Green's $\mathcal H$-class of an element](../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/green-s-relations/greens-hclass.md)
- [Solvable word problem for groups](../../presentations-and-decision-problems/word-problem-for-groups/word-problem-solvable.md)
- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidable membership gives an undecidable word problem over a band](subgroup-band-undecidable-word-problem.md)
- [A fixed subgroup with undecidable membership in a square of a free group](../../presentations-and-decision-problems/membership-and-equation-problems/subgroup-membership-problem/fixed-subgroup-membership-in-free-square.md)
- [Undecidable membership in the fibre product of a presentation](../../presentations-and-decision-problems/membership-and-equation-problems/subgroup-membership-problem/membership-in-presentation-fibre-product.md)

## Sources

- I. Dolinka, R. D. Gray and N. Ruškuc, [*On regularity and the word problem for free idempotent generated semigroups*](https://arxiv.org/abs/1412.5167v4), Proc. London Math. Soc. 114 (2017), 401–432; arXiv:1412.5167v4, §2, p. 4, §3, (3.1) on p. 7, Theorems 3.6–3.7 on p. 9 and 3.10 on p. 12, and §5, Theorems 5.3–5.5 and the intervening discussion, pp. 17–18.
