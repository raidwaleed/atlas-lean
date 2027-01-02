# Every compatible path can be realized by local opponents

Let $I$ be a finite nonempty player set, $B\subseteq I$ a team, $A$ a nonempty countable action set and $S$ a countable state set with initial state $s_0$. At each step the players act simultaneously. A total function $\delta:S\times A^I\to S$ determines the next state. For a team move $b\in A^B$ put

$$
N(s,b)=\{\delta(s,a):a\in A^I,\ a|_B=b\}.
$$

A history is a nonempty finite sequence of states starting at $s_0$, with each step possible under some joint action. Player $i$ has an observation map $o_i:S\to O_i$. Its view of $h=(s_0,\ldots,s_n)$ is the entire word $o_i(h)=(o_i(s_0),\ldots,o_i(s_n))$. A local strategy chooses one action for each such word.

Fix a tuple of local strategies $\sigma=(\sigma_i)_{i\in B}$. Its move at $h$ is $b_\sigma(h)=(\sigma_i(o_i(h)))_{i\in B}$. An infinite sequence starting at $s_0$ is compatible with $\sigma$ if at every $n\ge0$,

$$
s_{n+1}\in N\bigl(s_n,b_\sigma((s_0,\ldots,s_n))\bigr).
$$

For every choice of observation maps outside $B$ and every compatible sequence there exists a tuple of local strategies for $I\setminus B$ whose play against $\sigma$ is that sequence. The opposing tuple may depend on the sequence. If there are no opponents it is the unique empty tuple. No finite branching assumption is needed.

## Depends on

- [Concurrent game](../../../../Logic/temporal-logic/strategy-logic/concurrent-game.md)
- [Track](../../../../Logic/temporal-logic/strategy-logic/track-2.md), for legal state histories.
- [Strategy](../../../../Logic/temporal-logic/strategy-logic/strategy-2.md), restricted here to functions of a player's view.
- [Profile](../../../../Logic/temporal-logic/strategy-logic/profile.md)
- [Play](../../../../Logic/temporal-logic/strategy-logic/play.md)

## Proof depends on

- [Successor of a play](../../../../Logic/temporal-logic/strategy-logic/play-succ.md)

## Sources

- ATLAS, `library/CSLibExt/Logics/StrategyLogic.lean`, `Cslib.Logic.StrategyLogic.ConcurrentGame` and its `Track`, `Strategy`, `Profile` and `play`, for the concurrent game and play conventions only. The realization by local opponents is derived here.
