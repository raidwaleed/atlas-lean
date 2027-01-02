# Every Slater winner of a finite tournament belongs to its uncovered set

Let $A$ be a finite nonempty set and $T$ a tournament on $A$: for all distinct $a, b \in A$ exactly one of $a \, T \, b$ and $b \, T \, a$ holds, and $a \, T \, a$ never holds. Read $a \, T \, b$ as "$a$ beats $b$".

- For a strict linear order $\succ$ of $A$ let $d(\succ)$ be the number of pairs $(a, b) \in A \times A$ with $a \succ b$ and $b \, T \, a$, that is, the number of pairs of elements that $\succ$ and $T$ order differently. A *Slater order* of $T$ is a strict linear order of $A$ for which $d$ is as small as possible. A *Slater winner* of $T$ is the greatest element of some Slater order of $T$, that is, the element $x$ with $x \succ b$ for all $b \ne x$.
- An element $a$ *covers* an element $b$ if $a \, T \, b$ and, for every $c \in A$, $b \, T \, c$ implies $a \, T \, c$. The [*uncovered set*](../voting-rules/uncovered-set-contains-copeland-winners.md) of $T$ is the set of the elements that no element of $A$ covers.

Then every Slater winner of $T$ belongs to the uncovered set of $T$.

## Expansion

Let $x$ be the greatest element of a strict linear order $\succ$ and suppose that $y$ covers $x$. Exchange the places of $x$ and $y$ in the order. The pair $\{x, y\}$ was ordered differently by $\succ$ and $T$, and after the exchange it is not. For each $c$ that lies between $x$ and $y$, the number of the two pairs $\{x, c\}$ and $\{y, c\}$ that are ordered differently from $T$ does not increase, because $x \, T \, c$ implies $y \, T \, c$. No other pair changes its order. So $\succ$ is not a Slater order. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Laslier's book for the inclusion of the set of Slater winners in the uncovered set, compare the statement with it and give the place.

## Depends on

- [The uncovered set is nonempty and contains every Copeland winner, as a statement](../voting-rules/uncovered-set-contains-copeland-winners.md)

## Proof depends on

None.

## Sources

- J.-F. Laslier, *Tournament Solutions and Majority Voting*, Springer, 1997 (not read; unverified).
- P. Slater, "Inconsistencies in a schedule of paired comparisons", *Biometrika* 48 (1961), 303–312, for Slater orders (not read; unverified).
