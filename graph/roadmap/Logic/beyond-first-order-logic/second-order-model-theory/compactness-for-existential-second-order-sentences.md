# Compactness theorem for existential second-order sentences

Let $L$ be a first-order language with equality, with any set of symbols. An *existential second-order sentence* over $L$ is an expression $\exists R_1 \cdots \exists R_m \, \varphi$, where $m \ge 0$, the $R_i$ are different relation symbols that are not in $L$, each with an arity, and $\varphi$ is a first-order sentence over $L \cup \{R_1, \dots, R_m\}$. It is true in an $L$-structure $M$, that is, a nonempty set with an [interpretation of $L$](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md), if there are relations on the universe of $M$, of the arities of $R_1, \dots, R_m$, with which $M$ becomes a model of $\varphi$.

Let $\Sigma$ be a set of existential second-order sentences over $L$. If every finite subset of $\Sigma$ has a model, that is, an $L$-structure with nonempty universe in which all its sentences are true, then $\Sigma$ has a model.

## Expansion

Rename the symbols $R_i$ so that different sentences of $\Sigma$ have no such symbol in common, and let $\Sigma^*$ be the set of the first-order sentences that remain when the second-order quantifiers are removed, over the language $L^*$ that contains $L$ and all the renamed symbols. A model of a finite subset of $\Sigma$ can be expanded to a model of the corresponding finite subset of $\Sigma^*$, because the relations for different sentences can be chosen independently. By the compactness theorem for first-order logic $\Sigma^*$ has a model, and its reduct to $L$ is a model of $\Sigma$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the survey of Väänänen for the compactness of existential second-order logic, compare the statement with it and give the place.

## Depends on

- [Interpreting a first-order language](../../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md)

## Sources

- J. Väänänen, *Second-order and higher-order logic*, Stanford Encyclopedia of Philosophy, substantive revision 31 August 2024, <https://plato.stanford.edu/entries/logic-higher-order/> (not read; unverified).
