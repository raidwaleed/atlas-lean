# Reduction of many-sorted logic to one-sorted logic with sort predicates

Let $\Sigma$ be a [many-sorted first-order signature](background-theories-in-typed-first-order-logic.md) with a nonempty set $S$ of sorts. Its formulas are built with variables of each sort, equations between terms of the same sort, the relation symbols, the connectives, and quantifiers over the variables of each sort. In a $\Sigma$-structure every sort has a nonempty carrier.

Let $\Sigma^*$ be the one-sorted first-order language with equality that has the function and relation symbols of $\Sigma$, with the same numbers of arguments, and a new unary relation symbol $D_s$ for every sort $s \in S$. Its structures have nonempty domains. Let $\Sigma^*$ have enough variables for an injective map from the variables of all sorts of $\Sigma$ to those of $\Sigma^*$, and fix such a map. For a formula $\varphi$ of $\Sigma$, let $\varphi^*$ be the formula of $\Sigma^*$ that results when every variable is replaced by its image and, for every variable $x$ of sort $s$ with image $x'$, the quantifiers are replaced by the rules

$$(\forall x \, \psi)^* = \forall x' \, (D_s(x') \to \psi^*), \qquad (\exists x \, \psi)^* = \exists x' \, (D_s(x') \wedge \psi^*).$$

Let $\Delta$ be the set of the sentences $\exists x \, D_s(x)$ for all sorts $s$ and, for every function symbol $f$ of $\Sigma$ with argument sorts $s_1, \dots, s_n$, where $n \ge 0$, and value sort $s$, the sentence

$$\forall x_1 \cdots \forall x_n \bigl( D_{s_1}(x_1) \wedge \dots \wedge D_{s_n}(x_n) \to D_s(f(x_1, \dots, x_n)) \bigr),$$

which is read as $D_s(f)$ if $n = 0$.

Then, for every set $\Gamma$ of sentences of $\Sigma$ and every sentence $\varphi$ of $\Sigma$, the sentence $\varphi$ is true in every $\Sigma$-structure in which all sentences in $\Gamma$ are true if and only if $\varphi^*$ is true in every $\Sigma^*$-structure in which all sentences in $\Delta$ and all sentences $\gamma^*$ with $\gamma \in \Gamma$ are true.

## Expansion

A model $N$ of $\Delta$ gives a $\Sigma$-structure in which the carrier of the sort $s$ is the set where $D_s$ is true, with the functions and relations of $N$ restricted to these sets. Conversely, a $\Sigma$-structure $M$ gives a model of $\Delta$ whose domain is the disjoint union of the carriers of $M$. There $D_s$ is true exactly on the carrier of the sort $s$, the relations are those of $M$, and the functions of $M$ are extended in any way to arguments of other sorts. In both cases, by induction on the formula, a sentence $\psi$ of $\Sigma$ is true in the $\Sigma$-structure if and only if $\psi^*$ is true in the one-sorted structure. So a counterexample on one side gives a counterexample on the other side. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Enderton's book for the reduction of many-sorted logic to one-sorted logic, compare the statement with it, in particular the set of the additional sentences, and give the place.

## Depends on

- [Background theories in typed first-order logic](background-theories-in-typed-first-order-logic.md)
- [Interpreting a first-order language](../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Truth of an existential formula](truth-of-an-existential-formula.md)

## Sources

- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed., Harcourt/Academic Press, 2001 (not read; unverified).
