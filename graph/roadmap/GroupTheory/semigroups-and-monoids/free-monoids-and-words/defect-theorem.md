# Defect theorem for finite sets of words

Let $A$ be a set and let $A^*$ be the [free monoid of finite words](free-monoid-of-finite-words.md) over $A$, with the empty word $\varepsilon$ as identity. A set $X \subseteq A^*$ is a [code](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md) if two different nonempty finite sequences of elements of $X$ never have the same product. For $Y \subseteq A^*$ let $Y^*$ be the set of all products of finite sequences of elements of $Y$, where the empty product is $\varepsilon$.

Let $X \subseteq A^*$ be a finite set that is not a code. Then there is a code $Y \subseteq A^*$ such that $X \subseteq Y^*$ and $|Y| \le |X| - 1$.

## Expansion

If $\varepsilon \in X$, remove it. Otherwise, take two different sequences with the same product and cancel their common first terms. Then they begin with different words $x \ne y$ of $X$, and one of the two, say $x$, is $yw$ with $w \ne \varepsilon$. Replace $x$ by $w$ in $X$. The old set lies in $(\cdot)^*$ of the new one, and the total length of the words is smaller. If $w$ was already in $X$, the number of words has dropped. If not, rewrite the two sequences with the two terms $y, w$ in place of each $x$. Both then begin with $y$; cancel this common term. The first remainder begins with $w$. The second one is not empty, because it has the same product, and it begins with a word of $X$, which is not $w$. So the new set is again not a code. The total length cannot decrease for ever, so the procedure ends with a code, and the number of words must have dropped on the way. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lothaire's book for the defect theorem, compare the statement with it, in particular whether it speaks of the smallest free submonoid that contains the set, and give the place.

## Depends on

- [Free monoid of finite words](free-monoid-of-finite-words.md)
- [Is Code](../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/matrix-mortality-and-freeness/is-code.md)

## Proof depends on

- [Length-directed Levi's lemma](../../../TheoryOfComputation/decision-procedures/string-constraints-and-word-equations/levi-of-le.md)

## Sources

- M. Lothaire, *Combinatorics on Words*, Addison-Wesley, 1983 (not read; unverified).
- J. Berstel, D. Perrin, J.-F. Perrot and A. Restivo, "Sur le théorème du défaut", *Journal of Algebra* 60 (1979), 169–180 (not read; unverified).
