# Uniform positional winning strategies on winning regions

Let $G$ be a parity game on a finite, possibly empty set $V$ of positions. Each position has an owner (Even or Odd), a natural-number priority and at least one legal successor. A play is an infinite sequence of positions following legal moves. Under the max-parity condition, Even wins if the largest priority occurring infinitely often is even, and Odd wins if it is odd.

A positional strategy for player $p$ is a function $\sigma : V \to V$ choosing a legal successor at each position owned by $p$. Its values elsewhere do not matter. A play conforms to $\sigma$ if it follows that choice whenever $p$ moves. The strategy wins from $v$ if $p$ wins every conforming play starting at $v$. Write $W_p$ for the winning region of $p$, the set of positions from which some positional strategy for $p$ wins.

**Theorem.**

1. Every position lies in exactly one of $W_{\mathrm{Even}}$ and $W_{\mathrm{Odd}}$.
2. For each player $p$ there is a positional strategy for $p$ that wins from every position in $W_p$.
3. For any player $p$ and any positional strategy $\sigma$ for $p$, if $\sigma$ wins from $v$, then every play starting at $v$ and conforming to $\sigma$ stays in $W_p$ at every step.

## Relation to positional determinacy

This strengthens [positional determinacy from each position](finite-parity-games-are-positionally-determined.md), where the positional strategy may depend on the starting position, to one strategy per player.

The direct max-parity proof uses [Finite parity games are positionally determined](finite-parity-games-are-positionally-determined.md) for the first assertion. It does not use priority reversal.

## Proof sketch

Write $\Diamond$ and $\Box$ for the two players and $V_\Diamond$ and $V_\Box$ for the positions they own. Under the min-parity condition the least priority occurring infinitely often decides the winner. Memoryless determinacy for this condition (Jurdziński, Section 2, Theorem 1) gives a unique partition $(W_\Diamond, W_\Box)$ of the positions into winning regions, allowing empty parts, with a winning strategy for each player from its whole set. Recording only the choices at owned positions gives a function $\sigma : V_\Diamond \to V$ and likewise for the opponent. Such a strategy is closed on the winning set. [Reversing priorities](min-parity-and-max-parity-games-have-the-same.md) transports the statement to the max-parity condition with the same strategies.

This argument from min-parity uses [Min-parity and max-parity games have the same winners after reversing priorities](min-parity-and-max-parity-games-have-the-same.md).

## Sources

- M. Jurdziński, "Small progress measures for solving parity games", *STACS 2000*, LNCS 1770, Springer, 2000, <https://www.dcs.warwick.ac.uk/people/academic/Marcin.Jurdzinski/Papers/Jur00-STACS.pdf>, Section 2: Theorem 1 (memoryless determinacy: a unique partition into winning sets with a winning strategy for each player from its set) and the characterization of winning strategies closed on a set.
- E. Grädel and I. Walukiewicz, "Positional determinacy of games with infinitely many priorities", *Logical Methods in Computer Science* 2(4:6), 2006, <https://arxiv.org/pdf/cs/0610035>, Introduction, item (3): parity games are positionally determined.
