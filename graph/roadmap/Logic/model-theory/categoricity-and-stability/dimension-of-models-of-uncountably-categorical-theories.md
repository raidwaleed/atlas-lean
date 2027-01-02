# Dimension of models of uncountably categorical theories

Let $T$ be a [complete theory](omitting-types/complete-first-order-theory.md) with infinite models in a first-order language with at most countably many symbols. Suppose that $T$ is categorical in some uncountable cardinal $\kappa$, that is, any two models of $T$ of cardinality $\kappa$ are isomorphic.

For a model $M$ of $T$, a formula $\varphi(x, y_1, \dots, y_m)$ with $m \ge 0$ and a tuple $a \in M^m$, put $\varphi(M, a) = \{ c \in M : M \models \varphi(c, a) \}$. The formula $\varphi(x, a)$ is *strongly minimal* if, in every elementary extension $N$ of $M$, the set $\varphi(N, a)$ is infinite and each of its subsets that is definable in $N$ with parameters is finite or has a finite complement in $\varphi(N, a)$.

1. There are a formula $\varphi(x, y_1, \dots, y_m)$ and a complete type $p(y_1, \dots, y_m)$ of $T$ without parameters such that $p$ is realised in every model of $T$ and, for every model $M$ of $T$ and every tuple $a$ in $M$ that realises $p$, the formula $\varphi(x, a)$ is strongly minimal.
2. Fix such $\varphi$ and $p$. Let $M$ be a model of $T$ and let $a$ be a tuple in $M$ that realises $p$. A *basis* of $\varphi(M, a)$ is a maximal subset $C \subseteq \varphi(M, a)$ such that no $c \in C$ is algebraic over the elements of $C \setminus \{c\}$ and of $a$. All bases of $\varphi(M, a)$ have the same cardinality, which is called the *dimension* $\dim(M, a)$.
3. Let $M$ and $N$ be models of $T$, and let $a$ in $M$ and $b$ in $N$ realise $p$. There is an isomorphism from $M$ to $N$ that maps $a$ to $b$ if and only if $\dim(M, a) = \dim(N, b)$.

## Expansion

The theory $T$ is $\omega$-stable and has no Vaughtian pairs. So it has a prime model, in which every finite tuple realises an isolated type, and there is a minimal formula $\varphi(x, a_0)$ with parameters in this model. It is strongly minimal, and the type $p$ of $a_0$ is isolated, so it is realised in every model of $T$. That $\varphi(x, a_0)$ is strongly minimal is expressed by formulas that $a_0$ satisfies, so the same holds for every tuple that realises $p$ in a model of $T$. The exchange property of algebraic closure in a strongly minimal set shows that all bases have the same cardinality. If two dimensions are equal, a bijection between bases extends to a partial elementary map from $\varphi(M, a)$ and $a$ onto $\varphi(N, b)$ and $b$. An isomorphism that maps $a$ to $b$ maps bases to bases, so the dimensions are equal in that case. As $M$ is prime over $\varphi(M, a)$ and $a$, the partial map extends to an elementary embedding of $M$ into $N$. Its image contains $\varphi(N, b)$ and $b$, so it is all of $N$, because there are no Vaughtian pairs. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Baldwin and Lachlan for the classification of the models by the dimension of a strongly minimal set, compare the statement with it, in particular the choice of the parameters, and give the place.

## Depends on

- [Complete first-order theory](omitting-types/complete-first-order-theory.md)
- [Is Strongly Minimal Formula](definable-sets-types-and-algebraic-closure-with/is-strongly-minimal-formula.md)
- [Is Basis In](strongly-minimal-sets-bases-and-partial-elementa/is-basis-in.md)
- [Acl In](strongly-minimal-sets-bases-and-partial-elementa/acl-in.md)
- [Maximal theories with named coordinates](../first-order-structures-and-their-theories/complete-types-over-a-theory/maximal-theories-with-named-coordinates.md), for complete types

## Proof depends on

- [Is Isolated](definable-sets-types-and-algebraic-closure-with/is-isolated.md)
- [Exists is Basis In](strongly-minimal-sets-bases-and-partial-elementa/exists-is-basis-in.md)

- [A theory in a countable language with only infinite models that is categorical in an uncountable cardinal is $\omega$-stable](omega-stable-of-categorical.md)
- [Uncountable categoricity excludes Vaughtian pairs](not-has-vaughtian-pair-of-categorical.md)
- [Constructible prime models over arbitrary sets](prime-and-constructible-models-over-sets/exists-elementary-substructure-is-prime.md)
- [Existence of minimal formulas](minimal-and-minimal-formulas-in-stable-theories/exists-is-minimal-formula.md)
- [Minimal formulas are strongly minimal](uniform-finiteness-without-vaughtian-pairs/is-strongly-minimal-formula.md)
- [Strong minimality is minimality in every elementary extension](uniform-finiteness-without-vaughtian-pairs/is-strongly-minimal-formula-iff.md)
- [Principal partial types are realized in every model of a complete theory](omitting-types/principal-type-realized-in-every-model.md)
- [Exchange](strongly-minimal-sets-bases-and-partial-elementa/mem-acl-in-insert-of-mem-acl-in-insert.md)
- [Partial elementary bijections between strongly minimal sets](strongly-minimal-sets-bases-and-partial-elementa/exists-is-partial-elementary-bij-on-of-i.md)
- [Ramsey, Lemma 7.1](uncountable-categoricity-from-stability-without/is-prime-over-def-set-union-range.md)
- [Ramsey, Lemma 7.1](uncountable-categoricity-from-stability-without/surjective-of-def-set-subset-range.md)

## Sources

- J. T. Baldwin and A. H. Lachlan, "On strongly minimal sets", *The Journal of Symbolic Logic* 36 (1971), 79–96 (not read; unverified).
- D. Marker, *Model Theory: An Introduction*, Springer, 2002 (not read; unverified).
