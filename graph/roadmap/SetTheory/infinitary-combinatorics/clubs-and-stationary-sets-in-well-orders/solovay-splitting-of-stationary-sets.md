# Solovay's splitting of stationary subsets of a regular uncountable cardinal

The axiom of choice is assumed. Let $\kappa$ be a [regular](../../cardinal-arithmetic/regular-and-singular-cardinals/regularity-of-an-infinite-cardinal.md) uncountable cardinal, a successor or a limit cardinal, and let $S$ be a [stationary](is-stationary.md) subset of $\kappa$, in the well-order of the ordinals below $\kappa$. Then there are stationary subsets $S_\xi$ of $\kappa$, for $\xi < \kappa$, that are pairwise disjoint and whose union is $S$.

## Expansion

One may assume that $S$ consists of limit ordinals greater than $\omega$, since these form a club in $\kappa$. Then $S$ is the union of the set of the $\alpha \in S$ with $\operatorname{cf}(\alpha) < \alpha$ and the set of the regular cardinals in $S$, so at least one of these two sets is stationary.

In the first case Fodor's lemma, for the function $\alpha \mapsto \operatorname{cf}(\alpha)$, gives a stationary $T \subseteq S$ whose elements all have the same cofinality $\mu < \kappa$. Choose for each $\alpha \in T$ a strictly increasing sequence $(a^\alpha_\xi)_{\xi < \mu}$ that is cofinal in $\alpha$. In the second case let $R$ be the set of the regular cardinals in $S$ and let $T$ be the set of the $\alpha \in R$ for which $R \cap \alpha$ is not stationary in $\alpha$. This set is stationary: for a given club $C$, let $\alpha$ be the least limit point of $C$ that lies in $R$; then the limit points of $C$ below $\alpha$ form a club in $\alpha$ without elements of $R$, so $\alpha \in C \cap T$. Choose for each $\alpha \in T$ a strictly increasing continuous sequence $(a^\alpha_\xi)_{\xi < \alpha}$ that is cofinal in $\alpha$ and has no term in $T$.

In both cases there is a $\xi$ such that for every $\eta < \kappa$ the set of the $\alpha \in T$ for which $a^\alpha_\xi$ is defined and at least $\eta$ is stationary. Otherwise there are, for each $\xi$, an ordinal $\eta(\xi) < \kappa$ and a club $C_\xi$ such that $a^\alpha_\xi < \eta(\xi)$ for all $\alpha \in C_\xi \cap T$ for which $a^\alpha_\xi$ is defined. In the first case take an $\alpha \in T \cap \bigcap_{\xi < \mu} C_\xi$ that is greater than the supremum of the $\eta(\xi)$ with $\xi < \mu$; its sequence would not be cofinal in $\alpha$. In the second case the limit ordinals $\gamma < \kappa$ with $\gamma \in C_\xi$ and $\eta(\xi) < \gamma$ for all $\xi < \gamma$ form a club, and for two such elements $\gamma < \alpha$ of $T$ the continuity of the sequence would give $a^\alpha_\gamma = \gamma \in T$, which was excluded.

With this $\xi$, the function $\alpha \mapsto a^\alpha_\xi$ is regressive. Fodor's lemma, applied for every $\eta < \kappa$, shows that it takes some value $\ge \eta$ on a stationary set. Since $\kappa$ is regular, it takes $\kappa$ different values on stationary sets, and these sets are pairwise disjoint. The rest of $S$ is added to one of them. The axiom of choice is used for the choice of the sequences, of the clubs $C_\xi$ and in Fodor's lemma. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Solovay's article for the decomposition of a stationary set into disjoint stationary sets, compare the statement with it and give the place.

## Depends on

- [Stationary set](is-stationary.md)
- [Club set](is-club.md)
- [Regularity of an infinite cardinal](../../cardinal-arithmetic/regular-and-singular-cardinals/regularity-of-an-infinite-cardinal.md)

## Proof depends on

- [Fodor's pressing-down lemma](fodor-pressing-down-lemma.md)
- [Intersections of fewer than cofinality many clubs](intersection-of-few-clubs.md)
- [The least size of a cofinal subset](../../cardinal-arithmetic/cofinality-of-a-preorder/the-least-size-of-a-cofinal-subset.md)

## Related topics

- [Ulam's splitting of stationary subsets of a successor cardinal](ulam-splitting-of-stationary-sets.md)

## Sources

- R. M. Solovay, "Real-valued measurable cardinals", in *Axiomatic Set Theory*, Proceedings of Symposia in Pure Mathematics 13, Part 1, American Mathematical Society, 1971, 397–428 (not read; unverified).
- T. Jech, *Set Theory*, third millennium edition, Springer Monographs in Mathematics, Springer, 2003 (not read; unverified).
