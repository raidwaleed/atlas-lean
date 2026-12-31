# Finite winning trees and a uniform first-visit bound for private teams

Consider a total concurrent game with a finite nonempty set $I$ of players, a team $B\subseteq I$, a nonempty countable action set $A$, a countable state set $S$, initial state $s_0$ and target $F\subseteq S$. For an observation map $o_i:S\to O_i$, a local strategy of player $i$ chooses one action as a function of the word $o_i(s_0),\ldots,o_i(s_n)$ of all observations through the current state. A tuple of local team strategies wins if the play visits $F$ against every tuple of local opposing strategies.

Assume that for every state $s$ and team move $b\in A^B$ the set of possible successor states

$$
N(s,b)=\{\delta(s,a):a\in A^I,\ a|_B=b\}
$$

is finite. Here $\delta:S\times A^I\to S$ is the simultaneous transition function. The number of joint actions giving the same successor need not be finite.

A **finite winning tree** is a finite set of legal state histories containing $(s_0)$ and closed under nonempty prefixes. A child appends one state. The following conditions are required:

- A history is a leaf exactly when its last state belongs to $F$. Thus each leaf ends at the first visit to $F$.
- Each nonleaf $h$ ending at $s$ has a label $b_h\in A^B$. Its children are exactly the histories obtained by appending one state from $N(s,b_h)$.
- For every $i\in B$, any two nonleaves with equal observation words for $i$ have the same $i$-component of their labels.

The team has a winning tuple if and only if a finite winning tree exists. Moreover, for each winning tuple $\sigma$ there is an integer $D_\sigma\ge0$ such that every play against $\sigma$ first visits $F$ by time $D_\sigma$, counting the initial state as time zero. The same tuple wins with the same bound for all choices of the opponents' observation maps.

If $s_0\in F$, the root alone suffices and the bound is zero. An empty team has one empty move. Either side, when empty, has one tuple of strategies.

## Depends on

- [Concurrent game](../../../../Logic/temporal-logic/strategy-logic/concurrent-game.md)
- [Track](../../../../Logic/temporal-logic/strategy-logic/track-2.md)
- [Strategy](../../../../Logic/temporal-logic/strategy-logic/strategy-2.md), with actions depending only on the player's observation word.
- [Profile](../../../../Logic/temporal-logic/strategy-logic/profile.md)
- [Play](../../../../Logic/temporal-logic/strategy-logic/play.md)

## Proof depends on

- [Every compatible path can be realized by local opponents](every-compatible-path-can-be-realized-by-local-opponents.md)
- [Kőnig's lemma for inverse systems](../../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md), for truncation of histories avoiding the target.
- [Successor of a play](../../../../Logic/temporal-logic/strategy-logic/play-succ.md)

## Sources

- ATLAS, `library/CSLibExt/Logics/StrategyLogic.lean`, `Cslib.Logic.StrategyLogic.ConcurrentGame` and its `Track`, `Strategy`, `Profile` and `play`, for the concurrent game and play conventions only. The tree criterion, uniform bound and independence from the opponents' observations are derived here.
