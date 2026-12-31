# Strictness of the quantifier alternation hierarchy of first-order logic on finite words

Let $A$ be a finite alphabet with at least two letters. A nonempty finite word $w = w_0 w_1 \cdots w_{k-1}$ over $A$ is the first-order structure with domain $\{0, 1, \ldots, k-1\}$, the strict numerical order $<$, and for each letter $a \in A$ a unary predicate $Q_a$, true at $i$ exactly when $w_i = a$. Sentences use these predicates, $<$, equality, the Boolean connectives and quantifiers over positions. For $n \ge 0$, a sentence is $\Sigma_n$ if it is in prenex form and its quantifier prefix can be divided into $n$ successive blocks, empty blocks allowed, with existential quantifiers in the odd-numbered blocks and universal quantifiers in the even-numbered blocks.

For every $n \ge 1$ there is a $\Sigma_{n+1}$-sentence $\theta$ such that no $\Sigma_n$-sentence holds in exactly the same nonempty words over $A$ as $\theta$.

## Depends on

None.

## Proof depends on

- [The Straubing–Thérien hierarchy is strict](varieties-and-algebraic-characterizations/the-straubing-therien-hierarchy-is-infinite.md), for the strictness of the language hierarchy over alphabets with at least two letters

## Expansion

A source check compares the statement with the cited works. The remaining step is the correspondence between the logic and the [Straubing–Thérien hierarchy](varieties-and-algebraic-characterizations/the-straubing-therien-hierarchy-is-infinite.md): the $\Sigma_n$-sentences define, on nonempty words, exactly the languages of level $n - 1/2$ (Perrin and Pin); with the strictness page this gives the statement, since level $n$ lies in level $n + 1/2$.

## Related topics

- [Schützenberger's theorem, converse direction: aperiodic syntactic monoid implies star-free](schutzenberger-converse.md): star-free languages, the languages definable in this logic.

## Sources

- W. Thomas, "Classifying regular events in symbolic logic", *Journal of Computer and System Sciences* 25 (1982), 360–376 (not read; unverified), for the correspondence between quantifier alternation and the dot-depth hierarchy.
- D. Perrin and J.-É. Pin, "First-order logic and star-free sets", *Journal of Computer and System Sciences* 32 (1986), 393–406 (not read; unverified), for the logic with the order predicate alone.
- J. A. Brzozowski and R. Knast, "The dot-depth hierarchy of star-free languages is infinite", *Journal of Computer and System Sciences* 16 (1978), 37–55 (not read; unverified), for the strictness of the dot-depth hierarchy.
