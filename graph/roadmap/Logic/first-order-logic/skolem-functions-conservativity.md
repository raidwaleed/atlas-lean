# Skolem functions and conservative extensions of first-order theories

Let $L$ be a first-order language with equality, of any cardinality, and let $T$ be a set of $L$-sentences. Structures have nonempty domains, and $T \models \sigma$ means that the sentence $\sigma$ is true in every model of $T$. Let $(\varphi_i)_{i \in I}$ be a family of $L$-formulas, where the free variables of $\varphi_i$ are among $x_1, \dots, x_{n_i}, y$ with $n_i \ge 0$. For each $i \in I$ let $f_i$ be a new function symbol with $n_i$ arguments, that is, a new constant symbol if $n_i = 0$; these symbols are different from each other. Let $L'$ be the language $L$ with all symbols $f_i$ added, and let $T'$ be the set $T$ together with the $L'$-sentences

$$\forall x_1 \cdots \forall x_{n_i} \bigl( \exists y \, \varphi_i(x_1, \dots, x_{n_i}, y) \to \varphi_i(x_1, \dots, x_{n_i}, f_i(x_1, \dots, x_{n_i})) \bigr), \qquad i \in I.$$

Then $T'$ is a conservative extension of $T$: for every $L$-sentence $\sigma$,

$$T' \models \sigma \quad \text{if and only if} \quad T \models \sigma.$$

## Expansion

If $T \models \sigma$, then $T' \models \sigma$, since $T'$ contains $T$. For the converse, let $M$ be a model of $T$. For each $i$ and each choice of values for $x_1, \dots, x_{n_i}$ in $M$, let $f_i$ take a value $y$ in $M$ for which $\varphi_i$ is true, if there is one, and any value otherwise. This makes $M$ a model of $T'$, with the same truth values for all $L$-sentences. So if $T' \models \sigma$, then $\sigma$ is true in $M$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van Dalen's book for the theorem that adding Skolem functions is a conservative extension, compare the statement with it, in particular the form of the Skolem axioms and whether one or several functions are added, and give the place.

## Depends on

- [Interpreting a first-order language](../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Truth of an existential formula](truth-of-an-existential-formula.md)

## Related topics

- [Skolemization preserves satisfiability](automated-deduction/skolemization-preserves-satisfiability.md)

## Sources

- D. van Dalen, *Logic and Structure*, 4th ed., Springer, 2004 (not read; unverified).
- J. R. Shoenfield, *Mathematical Logic*, Addison-Wesley, 1967 (not read; unverified).
