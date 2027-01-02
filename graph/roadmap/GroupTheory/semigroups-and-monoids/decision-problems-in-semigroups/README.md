# Decision problems in semigroups and monoids

Finitely presented semigroups, monoids and inverse monoids in which the word, submonoid membership or conjugacy problem is undecidable, even under strong finiteness or rewriting hypotheses.

An *inverse monoid* is a monoid in which every element $m$ has exactly one [mutual inverse](mutual-inverse.md), that is, one element $m^{-1}$ with $mm^{-1}m = m$ and $m^{-1}mm^{-1} = m^{-1}$; an *inverse semigroup* is defined in the same way without an identity. For a set $A$, words over $A \cup A^{-1}$ are inverted [formally](inverse-word.md), by $(x_1 \cdots x_n)^{-1} = x_n^{-1} \cdots x_1^{-1}$ with $(a^{-1})^{-1} = a$. The inverse monoid $\mathrm{Inv}\langle A \mid u_i = v_i \ (i \in I) \rangle$ is the [monoid of all words over $A \cup A^{-1}$ modulo the smallest congruence](monoid-of.md) that contains the [Vagner relations](vagner-rel.md) $ww^{-1}w = w$ and $ww^{-1}uu^{-1} = uu^{-1}ww^{-1}$ for all words $u, w$, and the relations $u_i = v_i$. It is [an inverse monoid](monoid-exists-unique-inverse.md). Without relations $u_i = v_i$ it is the *free inverse monoid* on $A$, the monoid of all words over $A \cup A^{-1}$ modulo the Vagner relations alone; in general, $\mathrm{Inv}\langle A \mid u_i = v_i \ (i \in I) \rangle$ is the quotient of the free inverse monoid on $A$ by the congruence its relations generate. The inverse semigroup with the same presentation is the [semigroup of nonempty words modulo the same relations](semigroup-of.md), for nonempty words $u_i, v_i$, and is [an inverse semigroup](semigroup-exists-unique-inverse.md).

A presentation is finite when $A$ and the set of relations are finite, for [monoids](is-finite-presentation.md) and for [semigroups](is-finite-semigroup-presentation.md). A monoid presentation is [special](is-special.md) when every relation has the form $r_i = 1$, and [positive](is-positive-special.md) when moreover every $r_i$ is a nonempty word over $A$. The word problem asks whether two words represent the same element, of the [monoid](word-problem.md) or of the [semigroup](semigroup-word-problem.md); for finite $A$ it is a decision problem on words, again for [monoids](has-decidable-word-problem.md) and for [semigroups](has-decidable-semigroup-word-problem.md). The maximal group image of $\mathrm{Inv}\langle A \mid R \rangle$ is the [group $\mathrm{Gp}\langle A \mid R \rangle$](group-of.md) with the same generators and relations, by its [universal property](to-group-of-universal.md).

The word problem of a free inverse monoid is decidable (Scheiblich, Munn): its elements are represented by Munn trees, finite subtrees of the Cayley graph of the free group. A word over $A \cup A^{-1}$ represents an idempotent of the free inverse monoid on $A$ exactly when it freely reduces to the empty word, that is, when its image in the [free group](to-free-group.md) on $A$ is $1$. The relator of a special inverse monoid need not be freely reduced: $\mathrm{Inv}\langle a \mid \rangle$ is the free inverse monoid of rank one, while $\mathrm{Inv}\langle a \mid aa^{-1} = 1 \rangle$ is the bicyclic monoid.

Mathematics Subject Classification (MSC2020): 20M05.

- [Monoid factorisation, decipherable codes and undecidability in semigroups: core results](monoid-factorisation-decipherable-core-results.md)
- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)
- [Some one-relator inverse monoid has undecidable word problem](one-relator-inverse-monoid-undecidable-word.md)
- [Positive two-relator inverse monoids encode submonoid membership](positive-two-relator-inverse-monoid-membership-encoding.md)
- [Some positive two-relator inverse monoid has undecidable word problem](positive-two-relator-inverse-monoid-undecidable.md)
- [Decision problems for amalgams of inverse semigroups](inverse-semigroup-amalgams/README.md)
- [The biordered set of idempotents of a semigroup](idempotent-biorder.md)
- [The free idempotent generated semigroup of a biordered set](free-idempotent-generated-semigroup.md)
- [The multiplication defining the subgroup band $B_{G,H}$](subgroup-band.md)
- [The five classes of the subgroup band](subgroup-band-classes.md)
- [Nontrivial maximal subgroups over the subgroup band](subgroup-band-maximal-subgroups.md)
- [Computable coordinates for the two copies of the group rectangle](subgroup-band-coordinates.md)
- [Testing subgroup membership by one equality of idempotent words](subgroup-band-membership-test.md)
- [From the word problem over the subgroup band to membership in the subgroup](subgroup-band-membership-reduction.md)
- [Undecidable membership gives an undecidable word problem over a band](subgroup-band-undecidable-word-problem.md)
- [An undecidable word problem over a finite band despite decidable word problems in all maximal subgroups](undecidable-word-problem-over-a-finite-band.md)
- [Some monoid with a finite complete presentation has undecidable c-conjugacy problem](monoid-finite-complete-undecidable-c-conjugacy.md)
- [An inverse monoid with uniformly hyperbolic Schützenberger graphs can have undecidable word problem](inverse-monoid-hyperbolic-schutzenberger-graphs-undecidable.md)
- [Freeness of finitely generated subsemigroups of F2 x F2 is undecidable](freeness-of-subsemigroups-undecidable.md)
- [Intersection, universality and recognizability of rational subsets of the queue monoid are undecidable](rational-subsets-of-queue-monoid-undecidable.md)
- [Monoid of queue actions](monoid-of-queue-actions.md)
- [Some finitely presented homogeneous monoid has undecidable o-conjugacy problem](homogeneous-monoid-undecidable-o-conjugacy.md)
- [Some word-hyperbolic special monoid has undecidable Diophantine problem](word-hyperbolic-special-monoid-undecidable-equations.md)
- [The isomorphism problem is undecidable for word-hyperbolic semigroups](word-hyperbolic-semigroups-isomorphism-undecidable.md)
- [Whether a finite F*-inverse monoid is strongly E*-unitary over finite groups is undecidable](finite-f-inverse-monoid-strong-e-unitary-undecidable.md)
- [Word](word.md)
- [Nonempty Word](nonempty-word.md)
- [Inverse Word](inverse-word.md)
- [Inverse Word inverse Word](inverse-word-inverse-word.md)
- [Inverse Word mul](inverse-word-mul.md)
- [Inverse Nonempty Word](inverse-nonempty-word.md)
- [Inverse Nonempty Word mul](inverse-nonempty-word-mul.md)
- [Inverse Nonempty Word inverse Nonempty Word](inverse-nonempty-word-inverse-nonempty-w.md)
- [Vagner Rel](vagner-rel.md)
- [Relations](relations.md)
- [Monoid Of](monoid-of.md)
- [Semigroup Of](semigroup-of.md)
- [Monoid Word](monoid-word.md)
- [Mutual Inverse](mutual-inverse.md)
- [Monoid exists Unique inverse](monoid-exists-unique-inverse.md)
- [Semigroup exists Unique inverse](semigroup-exists-unique-inverse.md)
- [Monoid Word eq of rel](monoid-word-eq-of-rel.md)
- [Is Finite Presentation](is-finite-presentation.md)
- [Is Finite Semigroup Presentation](is-finite-semigroup-presentation.md)
- [Is Special](is-special.md)
- [Is Positive Special](is-positive-special.md)
- [Word Problem](word-problem.md)
- [Semigroup Word Problem](semigroup-word-problem.md)
- [To Free Group](to-free-group.md)
- [Group Relators](group-relators.md)
- [Group Of](group-of.md)
- [To Group Of](to-group-of.md)
- [To Group Of monoid Word](to-group-of-monoid-word.md)
- [To Group Of surjective](to-group-of-surjective.md)
- [To Group Of universal](to-group-of-universal.md)
- [Presented Semigroup](presented-semigroup.md)
- [Mk](mk.md)
- [Mk eq mk iff](mk-eq-mk-iff.md)
- [Mk eq mk of rel](mk-eq-mk-of-rel.md)
- [Context Step](context-step.md)
- [Mk eq mk iff rewrites](mk-eq-mk-iff-rewrites.md)
- [Lift](lift.md)
- [Quasi Identity](quasi-identity.md)
- [Premise Relation](premise-relation.md)
- [Holds In](holds-in.md)
- [Holds In iff forall hom](holds-in-iff-forall-hom.md)
- [Encoded Word Problem](encoded-word-problem.md)
- [Has Decidable Word Problem](has-decidable-word-problem.md)
- [Encoded Semigroup Word Problem](encoded-semigroup-word-problem.md)
- [Has Decidable Semigroup Word Problem](has-decidable-semigroup-word-problem.md)
- [Monoid factorisation, decipherable codes and undecidability in semigroups: core results](monoid-factorisation-decipherable-core-results.md)
- [Rédei's theorem on finitely generated commutative semigroups](redei-theorem.md)

## Sources

- R. D. Gray, "Undecidability of the word problem for one-relator inverse monoids via right-angled Artin subgroups of one-relator groups", Inventiones Mathematicae 219 (2020), no. 3, 987–1008, https://doi.org/10.1007/s00222-019-00920-2; arXiv:1902.03822v3 (Section 3, "Preliminaries on inverse monoid presentations", in arXiv:1902.03822v3).
- E. Rodaro and P. V. Silva, "Amalgams of inverse semigroups and reversible two-counter machines", Journal of Pure and Applied Algebra 217 (2013), no. 4, 585–597, https://doi.org/10.1016/j.jpaa.2012.08.012; arXiv:1105.1905v1 (Section 2, "Inverse semigroups", of arXiv:1105.1905v1, for inverse semigroup presentations).
