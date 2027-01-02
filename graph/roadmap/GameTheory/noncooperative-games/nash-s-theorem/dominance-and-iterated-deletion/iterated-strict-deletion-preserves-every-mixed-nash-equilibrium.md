# Iterated strict deletion preserves every mixed Nash equilibrium

Let $G$ be a strategic game with finitely many players, a nonempty finite set $S_i$ of pure strategies for each player $i$, and real payoffs. Let $R^\infty$ be its [iterated strict-deletion limit](iterated-deletion-of-strictly-dominated-strategies.md), with the nonempty set $R_i^\infty \subseteq S_i$ for player $i$. The restriction of $G$ to $R^\infty$ has the strategy sets $R_i^\infty$ and the payoffs of $G$. A mixed profile of the restriction is also a mixed profile of $G$: the strategies outside $R^\infty$ get the weight $0$. The mixed profiles of $G$ that arise in this way are those supported in $R^\infty$.

Every [mixed Nash equilibrium](../is-mixed-nash.md) of $G$ is supported in $R^\infty$, and a mixed profile supported in $R^\infty$ is a Nash equilibrium of $G$ if and only if it is a Nash equilibrium of the restriction of $G$ to $R^\infty$.

## Proof sketch

By induction on rounds: an equilibrium supported in $R^k$ is an equilibrium of the restricted game, so it [gives zero weight](mixed-nash-equilibria-put-zero-weight-on-strictly-dominated-strategies.md) to strategies dominated relative to $R^k$. A strategy deleted at some stage is dominated against all surviving opponent profiles, hence also against the equilibrium mixture: some strategy that survives up to that stage does strictly better. So a best reply among all strategies is never deleted, and restoring deleted strategies creates no profitable deviation.

## Sources

- Y. Shoham and K. Leyton-Brown, *Multiagent Systems: Algorithmic, Game-Theoretic, and Logical Foundations*, electronic revision 1.1 (2010), Section 3.4.3, pp. 79–80, <https://www.masfoundations.org/download.html>: strict deletion, including domination by mixtures, preserves Nash equilibria.
- M. Yildiz, *Lecture Notes for 14.12 Economic Applications of Game Theory*, MIT OpenCourseWare (Fall 2012), [Chapter 5](https://old.ocw.mit.edu/courses/economics/14-12-economic-applications-of-game-theory-fall-2012/lecture-notes/MIT14_12F12_chapter5.pdf), Definition 5.1 (p. 67), and [Chapter 6](https://old.ocw.mit.edu/courses/economics/14-12-economic-applications-of-game-theory-fall-2012/lecture-notes/MIT14_12F12_chapter6.pdf), Theorem 6.2 (p. 86, pure equilibria), Exercise 6.1 (p. 89, asks for mixed support survival), and Section 6.5, solutions to Exercises 1 and 2 (p. 92, state mixed support survival and invariance).
