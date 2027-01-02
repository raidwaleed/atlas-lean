# The defect theorem for finite sets of words

Let $A$ be an alphabet, and let $X$ be a finite set of words over $A$ that is not a [code](../../../TheoryOfComputation/decision-procedures/word-equations-with-length/one-variable-solution-sets/codes-of-words.md): there are words $x_1, \dots, x_k, y_1, \dots, y_l \in X$ with $x_1 \cdots x_k = y_1 \cdots y_l$ for which it is not true that $k = l$ and $x_i = y_i$ for every $i$. The empty word may belong to $X$.

A submonoid $M$ of the free monoid $A^*$ of all words over $A$ is *free* if it has a *basis*, a set $Y \subseteq M$ of nonempty words such that every element of $M$ is a product $y_1 \cdots y_s$ with $s \ge 0$ and $y_1, \dots, y_s \in Y$ in exactly one way.

Then among the free submonoids of $A^*$ that contain $X$ there is a smallest one, which is contained in all the others, and its basis has at most $|X| - 1$ elements.

## Expansion

A submonoid $M$ of $A^*$ is free if and only if it is stable: $u, vw, uv, w \in M$ implies $v \in M$. An intersection of stable submonoids is stable, so the intersection $F$ of all free submonoids that contain $X$ is free, and it is the smallest one. Let $Y$ be its basis, and for a nonempty word $x$ in $X$ let $\alpha(x)$ be the first factor of $x$ in its factorisation over $Y$. Every $y \in Y$ is of the form $\alpha(x)$. Otherwise let $Z$ be the set of all words $z y^j$ with $z \in Y$, $z \ne y$ and $j \ge 0$. It is the basis of a free submonoid that is contained in $F$, contains $X$ and does not contain $y$, which is impossible. So $|Y|$ is at most the number of nonempty words in $X$. This proves the claim if the empty word belongs to $X$. If it does not, cancel common first words in the given relation; one gets $x_1 \cdots x_k = y_1 \cdots y_l$ with $k, l \ge 1$ and $x_1 \ne y_1$. Then $\alpha(x_1) = \alpha(y_1)$, since both are the first factor of the same word. So $\alpha$ takes the same value at two different elements of $X$, and $|Y| \le |X| - 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Berstel, Perrin and Reutenauer for the defect theorem and the free hull of a set of words, compare the statement, in particular for sets that contain the empty word, with it and give the place.

## Depends on

- [Codes of words](../../../TheoryOfComputation/decision-procedures/word-equations-with-length/one-variable-solution-sets/codes-of-words.md)
- [Is Free Submonoid](../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/is-free-submonoid.md)
- [Is Submonoid Basis](../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/is-submonoid-basis.md)

## Proof depends on

- [Stable submonoids of a free monoid are free](../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/free-submonoids-and-stability.md)

## Related topics

- [Nonperiodic morphisms of a binary alphabet are injective](../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/nonperiodic-binary-morphisms-are-injective.md)

## Sources

- J. Berstel, D. Perrin and C. Reutenauer, *Codes and Automata*, Cambridge University Press, 2009 (not read; unverified).
