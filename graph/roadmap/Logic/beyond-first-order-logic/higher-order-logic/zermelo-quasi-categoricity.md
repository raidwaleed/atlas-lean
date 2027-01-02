# Zermelo's quasi-categoricity theorem for second-order ZFC

Let $M$ be a nonempty set and $E$ a binary relation on $M$. For $a \in M$ put $\hat a = \{b \in M : b \mathrel{E} a\}$. The structure $(M, E)$ is a *model of second-order ZFC under full semantics* if the following hold.

- (Extensionality) If $\hat a = \hat b$, then $a = b$.
- (Foundation) If $\hat a \ne \emptyset$, then there is $b \in \hat a$ with $\hat a \cap \hat b = \emptyset$.
- (Pairing, union, power set) For all $a, b \in M$ there are $c, d, e \in M$ with $\hat c = \{a, b\}$, $\hat d = \bigcup_{x \in \hat a} \hat x$ and $\hat e = \{x \in M : \hat x \subseteq \hat a\}$.
- (Infinity) There is $a \in M$ such that some $b \in \hat a$ has $\hat b = \emptyset$, and for every $b \in \hat a$ there is $c \in \hat a$ with $\hat c = \hat b \cup \{b\}$.
- (Separation) For every $a \in M$ and every subset $X \subseteq M$ there is $c \in M$ with $\hat c = \hat a \cap X$.
- (Replacement) For every $a \in M$ and every function $F \colon M \to M$ there is $c \in M$ with $\hat c = \{F(b) : b \in \hat a\}$.
- (Choice) If $a \in M$, and the sets $\hat b$ for $b \in \hat a$ are nonempty and pairwise disjoint, then there is $c \in M$ such that $\hat c \cap \hat b$ has exactly one element for every $b \in \hat a$.

Then $(M, E)$ is a model of second-order ZFC under full semantics if and only if it is isomorphic to $(V_\kappa, \in)$ for some [strongly inaccessible cardinal](../../../SetTheory/cardinal-arithmetic/strongly-inaccessible-cardinal.md) $\kappa$, where $V_\kappa$ is the level $\kappa$ of the [cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md). In this case $\kappa$ and the isomorphism are unique.

The theorem is a statement of ordinary mathematics, that is, of ZFC. It does not say that such a cardinal exists.

## Expansion

Let $(M, E)$ be a model. Because separation and replacement hold for all subsets and all functions, every nonempty subset of $M$ has an $E$-minimal element: otherwise there would be an infinite descending chain in $M$, and since $M$ has an element with countably many members, replacement would give an element of $M$ whose members are the members of this chain, against foundation. So one can define $\pi(a) = \{\pi(b) : b \mathrel{E} a\}$ for $a \in M$ by recursion. By extensionality $\pi$ is injective, and it is an isomorphism from $(M, E)$ onto a transitive set $N$ with the relation $\in$. By separation and power set, $N$ contains, with each element, all its subsets and its power set. Let $\kappa$ be the set of the ordinals in $N$. By induction, $V_\alpha \in N$ for every $\alpha < \kappa$, and by replacement every element of $N$ has its rank in $N$, so $N = V_\kappa$. Replacement also shows that $\kappa$ is regular and that $2^\lambda < \kappa$ for every cardinal $\lambda < \kappa$, and infinity gives $\kappa > \omega$. Conversely, let $\kappa$ be strongly inaccessible. Every element of $V_\kappa$ has fewer than $\kappa$ elements, so by regularity the image of an element of $V_\kappa$ under a function from $V_\kappa$ to $V_\kappa$ is an element of $V_\kappa$; the other axioms are checked directly. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Zermelo's article for the theorems on the characteristic of a model and on isomorphism, compare the statement with them, in particular the treatment of urelements, of infinity and of choice, and give the place.

## Depends on

- [Strongly inaccessible cardinal: an uncountable regular strong limit cardinal](../../../SetTheory/cardinal-arithmetic/strongly-inaccessible-cardinal.md)
- [The cumulative hierarchy in ZF](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Henkin semantics for second-order logic](../../type-theoretic-foundations/henkin-semantics-for-second-order-logic.md)

## Proof depends on

- [$V_\kappa$ is a model of ZFC for an inaccessible cardinal $\kappa$](../../../SetTheory/large-cardinals/v-kappa-is-a-model-of-zfc.md)

## Related topics

- [Mostowski collapse of an extensional set](../../../SetTheory/axiomatic-set-theory/transitive-models-and-absoluteness/mostowski-collapse.md), for the relation $\in$ on a set

## Sources

- E. Zermelo, "Über Grenzzahlen und Mengenbereiche", *Fundamenta Mathematicae* 16 (1930), 29–47 (not read; unverified).
- S. Shapiro, *Foundations without Foundationalism: A Case for Second-order Logic*, Oxford University Press, 1991 (not read; unverified).
