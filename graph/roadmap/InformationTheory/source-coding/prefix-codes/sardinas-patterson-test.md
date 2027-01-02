# The Sardinas–Patterson test

Let $X$ be a finite set of nonempty words over an alphabet $A$, and let $\varepsilon$ be the empty word. The set $X$ is a [code](../../../TheoryOfComputation/decision-procedures/word-equations-with-length/one-variable-solution-sets/codes-of-words.md) if $x_1 \cdots x_k = y_1 \cdots y_l$ with $x_1, \dots, x_k, y_1, \dots, y_l \in X$ is possible only for $k = l$ and $x_i = y_i$ for every $i$.

For sets $P$ and $Q$ of words let $P^{-1} Q$ be the set of all words $w$ such that $p w \in Q$ for some $p \in P$. Put

$$
U_1 = X^{-1} X \setminus \{\varepsilon\}, \qquad U_{n+1} = X^{-1} U_n \cup U_n^{-1} X \quad (n \ge 1).
$$

Then $X$ is a code if and only if $\varepsilon \notin U_n$ for every $n \ge 1$.

Moreover, every word in every $U_n$ is a suffix of a word in $X$. So only finitely many different sets occur among the $U_n$; if $i < j$ and $U_i = U_j$, then $X$ is a code if and only if $\varepsilon$ belongs to none of the sets $U_1, \dots, U_{j-1}$.

## Expansion

By induction on $n$, for every $w \in U_n$ there are words $x_1, \dots, x_k, y_1, \dots, y_l$ in $X$ with $k, l \ge 1$, $x_1 \ne y_1$ and $x_1 \cdots x_k w = y_1 \cdots y_l$. So if $\varepsilon \in U_n$, the set $X$ is not a code. Conversely, suppose that $X$ is not a code. Cancelling common first words in a relation that contradicts the definition, one gets $x_1 \cdots x_k = y_1 \cdots y_l$ with $k, l \ge 1$ and $x_1 \ne y_1$. One of the words $x_1$ and $y_1$ is a proper prefix of the other, and the remaining part $u$ of the longer one belongs to $U_1$. This gives an equation $u z_1 \cdots z_r = t_1 \cdots t_s$ with $r, s \ge 0$, $z_i, t_i \in X$ and $u \in U_n$, where $n = 1$. In any such equation with $u \ne \varepsilon$ there is a first word $t_1$. Either $u = t_1 v$, or $t_1 = u v$ with $v \ne \varepsilon$. In both cases $v \in U_{n+1}$, and after cancelling one gets such an equation for $v$ with a smaller value of $r + s$. So after finitely many steps the word $u$ is empty, and $\varepsilon$ belongs to some $U_n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Sardinas and Patterson for the condition for unique decomposition, or in the book of Berstel, Perrin and Reutenauer for the algorithm with their names, compare the definition of the sets and the statement with it and give the place.

## Depends on

- [Codes of words](../../../TheoryOfComputation/decision-procedures/word-equations-with-length/one-variable-solution-sets/codes-of-words.md)

## Proof depends on

None.

## Related topics

- [Unique decipherability in the monoid of regular languages is undecidable](../../../Combinatorics/combinatorics-on-words/unique-decipherability-in-language-monoids/unique-decipherability-of-regular-languages.md)

## Sources

- A. A. Sardinas and G. W. Patterson, "A necessary and sufficient condition for the unique decomposition of coded messages", *IRE Convention Record*, Part 8 (1953), 104–108 (not read; unverified).
- J. Berstel, D. Perrin and C. Reutenauer, *Codes and Automata*, Cambridge University Press, 2009 (not read; unverified).
