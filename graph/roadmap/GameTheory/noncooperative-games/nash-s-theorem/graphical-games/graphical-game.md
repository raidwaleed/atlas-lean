# Graphical game

Let $I$ be a set of players and, for each player $i$, let $S_i$ be a set of strategies; neither needs to be finite or nonempty. A *graphical game* with players $I$ and strategy sets $S_i$ consists of a simple graph $G$ on $I$ (undirected and without loops) and, for each player $i$, a local payoff table

$$
u_i : \prod_{j \in N[i]} S_j \to \mathbb{R},
$$

which assigns a real number to each choice of strategies of the players in the closed neighbourhood $N[i] = \{i\} \cup N(i)$ of $i$, where $N(i)$ is the set of neighbours of $i$ in $G$.

See [Payoff in a graphical game](payoff-in-a-graphical-game.md) for the payoff of a player at a strategy profile of all players, and [Strategic-form games as graphical games on the complete graph](strategic-form-games-as-graphical-games-on-the-complete-graph.md) for the representation of a strategic-form game on the complete graph.

## Remarks

A *graphical game* on players $I$ with strategy sets $S_i$ is given by an undirected graph $G$ on $I$ and, for each player $i$, a local payoff table $u_i : \prod_{j \in N[i]} S_j \to \mathbb{R}$ on the closed neighbourhood $N[i] = \{i\} \cup N(i)$. Derived here: if $G$ has loops or repeated edges, delete the loops and merge the repeated edges: every closed neighbourhood stays the same, so the same payoff tables give the same payoffs at every strategy profile of all players.

## Sources

- Michael Kearns, “Graphical Games”, Chapter 7 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007 ([author's copy](https://www.cis.upenn.edu/~mkearns/papers/agt-kearns.pdf)), §7.2, Definition 7.1 and the Remarks after it, pp. 161–162 (neighbourhoods $N(i)$ contain $i$ by convention; any normal-form game is a graphical game on the complete graph). Kearns works with $n$ players, finite (binary, the multiaction case being “straightforward”) action sets and payoffs in $[0,1]$; here the players and the strategies form arbitrary sets and the payoffs are real numbers.
