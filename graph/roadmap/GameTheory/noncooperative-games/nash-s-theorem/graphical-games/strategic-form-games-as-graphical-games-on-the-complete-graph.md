# Strategic-form games as graphical games on the complete graph

Let $\Gamma$ be a [strategic-form game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md) with players $I$, nonempty strategy sets $S_i$ and real payoffs $\pi_i$. There is a [graphical game](graphical-game.md) with the same players and strategy sets whose graph is the complete graph on $I$, in which any two distinct players are neighbours, and whose strategic form is $\Gamma$: for every player $i$ and every strategy profile $s$, the [payoff](payoff-in-a-graphical-game.md) of $i$ at $s$, which is the value of the local payoff table of $i$ at the restriction of $s$ to the closed neighbourhood of $i$ (here the set of all players), equals $\pi_i(s)$.

## Sources

- Michael Kearns, “Graphical Games”, Chapter 7 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, §7.2, Remarks after Definition 7.1, p. 162. Kearns works with $n$ players, finite (binary) action sets and payoffs in $[0,1]$.
