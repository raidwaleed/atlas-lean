# Payoff in a graphical game

Consider a [graphical game](graphical-game.md) with players $I$, strategy sets $S_i$, a simple graph $G$ on $I$ and local payoff tables $u_i$, where $u_i$ assigns a real number to each choice of strategies of the players in the closed neighbourhood $N[i] = \{i\} \cup N(i)$ of player $i$ and $N(i)$ is the set of neighbours of $i$ in $G$. The *payoff* of player $i$ at a strategy profile $s = (s_j)_{j \in I}$ of all players is

$$
u_i\bigl(s|_{N[i]}\bigr),
$$

the value of $u_i$ at the restriction of $s$ to $N[i]$.

See [Strategic-form games as graphical games on the complete graph](strategic-form-games-as-graphical-games-on-the-complete-graph.md) for the representation of a strategic-form game on the complete graph.

## Sources

- Michael Kearns, “Graphical Games”, Chapter 7 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, §7.2, Definition 7.1, pp. 161–162. Kearns works with $n$ players, finite (binary) action sets and payoffs in $[0,1]$.
