# Quadratic isoperimetric inequality for automatic groups

Let $G$ be an [automatic group](../free-groups/automorphisms-of-free-groups/automaticity-of-automorphism-groups-of-free-grou/is-automatic-group.md). Then $G$ is [finitely presented](finite-generation-and-presentation/finitely-presented-group.md).

Moreover, let $\langle X \mid R \rangle$ be any presentation of $G$ with a finite set $X$ of generators and a finite set $R$ of relators, which are elements of the [free group](../free-groups/free-group.md) $F(X)$. Then there is a constant $C > 0$ such that, for every integer $n \ge 1$, every word $w$ of length at most $n$ in the letters $x$ and $x^{-1}$, $x \in X$, that represents $1$ in $G$ is equal in $F(X)$ to a product

$$\prod_{i=1}^{N} g_i r_i^{\varepsilon_i} g_i^{-1}, \qquad 0 \le N \le C n^2, \quad g_i \in F(X), \ r_i \in R, \ \varepsilon_i \in \{1, -1\}.$$

## Expansion

Let $L$ be the regular language in the definition of an automatic group. Let $w = x_1 \cdots x_n$ represent $1$, and for $0 \le i \le n$ choose words $u_i \in L$ that represent $x_1 \cdots x_i$. Take words of least length. Then the length of $u_{i+1}$ exceeds the length of $u_i$ by at most a constant: after the end of $u_i$ the path of $u_{i+1}$ stays in a ball of fixed radius around this end, so on a long remaining part some state of the automaton occurs twice at the same group element, and the part between can be removed. The paths of $u_i$ and $u_{i+1}$ stay at a bounded distance from each other, so the loop formed by $u_i$, $x_{i+1}$ and $u_{i+1}$ is filled by at most a constant plus the larger of the two lengths many relators of bounded length. The lengths of the words $u_i$ are at most a constant times $n + 1$, and there are at most $n + 1$ such loops, one of them for the comparison of $u_n$ with $u_0$. This gives a finite presentation and a quadratic bound for it. For another finite presentation, one replaces each generator by a fixed word in the other generators; each relator that is translated in this way has a bounded cost, and so has the correction of each letter, so the bound changes only in its constant. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Epstein and his coauthors for the theorem that an automatic group is finitely presented and satisfies a quadratic isoperimetric inequality, compare the statement with it and give the place.

## Depends on

- [Automatic group](../free-groups/automorphisms-of-free-groups/automaticity-of-automorphism-groups-of-free-grou/is-automatic-group.md)
- [Finitely presented group](finite-generation-and-presentation/finitely-presented-group.md)
- [Free group](../free-groups/free-group.md)

## Proof depends on

- [Regular languages](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Language of a deterministic automaton](../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/dfa-accepts.md)

## Sources

- D. B. A. Epstein, J. W. Cannon, D. F. Holt, S. V. F. Levy, M. S. Paterson and W. P. Thurston, *Word Processing in Groups*, Jones and Bartlett, 1992 (not read; unverified).
