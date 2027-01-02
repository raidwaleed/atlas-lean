# Robinson's joint consistency theorem

Let $L_1$ and $L_2$ be first-order languages with equality, of any cardinality, such that every symbol that belongs to both has the same kind and the same number of arguments in both. Let $L_0 = L_1 \cap L_2$ be the language of the common symbols and $L_1 \cup L_2$ the language of all symbols. Structures have nonempty domains. A set of sentences is *satisfiable* if it has a model.

Let $T_0$ be a [complete theory](../model-theory/categoricity-and-stability/omitting-types/complete-first-order-theory.md) in $L_0$. Let $T_1 \supseteq T_0$ be a satisfiable set of $L_1$-sentences and $T_2 \supseteq T_0$ a satisfiable set of $L_2$-sentences. Then $T_1 \cup T_2$ is satisfiable, that is, some structure for $L_1 \cup L_2$ is a model of both $T_1$ and $T_2$.

## Expansion

Suppose that $T_1 \cup T_2$ is not satisfiable. By compactness there are a conjunction $\varphi_1$ of finitely many sentences in $T_1$ and a conjunction $\varphi_2$ of finitely many sentences in $T_2$ such that $\varphi_1$ implies $\neg \varphi_2$. Craig's interpolation theorem gives a sentence $\theta$ of $L_0$ that is implied by $\varphi_1$ and implies $\neg \varphi_2$. As $T_0$ is complete, it implies $\theta$ or $\neg \theta$. In the first case $T_2$ implies $\theta$, hence $\neg \varphi_2$, and it also implies $\varphi_2$. In the second case $T_1$ implies both $\theta$ and $\neg \theta$. Both cases contradict satisfiability. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Robinson's article for the theorem on the consistency of the union of two theories, compare the statement with it, in particular the hypothesis on the common part, and give the place.

## Depends on

- [Complete first-order theory](../model-theory/categoricity-and-stability/omitting-types/complete-first-order-theory.md)
- [Interpreting a first-order language](../model-theory/first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)

## Proof depends on

- [Compactness theorem for first-order logic](../model-theory/compactness-theorem-for-first-order-logic.md)
- [Craig interpolation for first-order logic](../proof-theory/craig-interpolation-for-first-order-logic.md)

## Related topics

- [Beth's definability theorem](../model-theory/beth-definability-theorem.md)

## Sources

- A. Robinson, "A result on consistency and its application to the theory of definition", *Indagationes Mathematicae* 18 (1956), 47–58 (not read; unverified).
- C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990 (not read; unverified).
