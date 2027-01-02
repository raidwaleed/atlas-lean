# The kernel and the bargaining set of a cooperative game

Let $v$ be a cooperative game with transferable utility on a finite set $N$ of players, with $v(\emptyset) = 0$, and let $\mathcal{B}$ be a partition of $N$ into nonempty coalitions, called blocks. For $x \in \mathbb{R}^N$ and $S \subseteq N$ write $x(S) = \sum_{i \in S} x_i$. Let $X$ be the set of all $x \in \mathbb{R}^N$ with $x(B) = v(B)$ for every block $B$ and $x_i \ge v(\{i\})$ for every $i \in N$.

Let $x \in X$, and let $i \ne j$ be two players in the same block.

- The *surplus* of $i$ against $j$ at $x$ is $s_{ij}(x) = \max \{ v(S) - x(S) : S \subseteq N,\ i \in S,\ j \notin S \}$.
- An *objection* of $i$ against $j$ at $x$ is a pair $(S, y)$ of a coalition $S$ with $i \in S$, $j \notin S$ and a vector $y \in \mathbb{R}^S$ with $y(S) = v(S)$ and $y_k > x_k$ for every $k \in S$.
- A *counterobjection* to $(S, y)$ is a pair $(T, z)$ of a coalition $T$ with $j \in T$, $i \notin T$ and a vector $z \in \mathbb{R}^T$ with $z(T) = v(T)$, $z_k \ge x_k$ for every $k \in T$, and $z_k \ge y_k$ for every $k \in S \cap T$.

The *kernel* for $\mathcal{B}$ is the set of all $x \in X$ such that, for all $i \ne j$ in the same block, $s_{ij}(x) \le s_{ji}(x)$ or $x_j = v(\{j\})$. The *bargaining set* for $\mathcal{B}$ is the set of all $x \in X$ such that, for all $i \ne j$ in the same block, every objection of $i$ against $j$ at $x$ has a counterobjection.

The kernel for $\mathcal{B}$ is contained in the bargaining set for $\mathcal{B}$.

## Expansion

Let $x$ be in the kernel and let $(S, y)$ be an objection of $i$ against $j$. If $x_j = v(\{j\})$, then $T = \{j\}$ with $z_j = v(\{j\})$ is a counterobjection, as $j \notin S$. Otherwise $s_{ji}(x) \ge s_{ij}(x) \ge v(S) - x(S)$, and $T$ is chosen as a coalition at which the maximum $s_{ji}(x)$ is attained. Then $v(T) - x(T) \ge y(S) - x(S)$. Since $y_k > x_k$ on $S$ and $i \in S \setminus T$, it follows that $v(T) > x(T \setminus S) + y(S \cap T)$. So $T$ can pay $x_k$ to its members outside $S$ and $y_k$ to its members in $S$, and it gives what is left to $j$ in addition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Davis and Maschler for the inclusion of the kernel in the bargaining set, compare the statement and the definitions of objection and counterobjection with it and give the place.

## Depends on

- [Cooperative game with transferable utility](shapley-value/coop-game.md), for the games

## Proof depends on

None.

## Sources

- M. Davis and M. Maschler, *The kernel of a cooperative game*, Naval Research Logistics Quarterly 12 (1965), 223–259 (not read; unverified).
- M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994 (not read; unverified).
