# Dirac's theorem on long cycles in finite 2-connected graphs

Let $k \ge 2$ be an integer, and let $G$ be a finite simple graph that is [2-vertex-connected](connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), that is, $G$ has at least three vertices, is connected, and remains connected when any one vertex is removed. Suppose that every vertex of $G$ has at least $k$ neighbours.

Then $G$ has a [cycle](cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md) that visits every vertex exactly once, or $G$ has a cycle of length at least $2k$.

## Expansion

Let $x_0, x_1, \dots, x_m$ be a path in $G$ with as many vertices as possible. Then all neighbours of $x_0$ and of $x_m$ lie on this path.

*First case:* there are $i < j$ such that $x_0$ is adjacent to $x_j$ and $x_m$ is adjacent to $x_i$. Choose such $i$ and $j$ with $j - i$ as small as possible. Then $x_0, \dots, x_i, x_m, x_{m-1}, \dots, x_j$ are in this order the vertices of a cycle $Z$. If $j = i + 1$, then $Z$ contains all vertices of the path, and so all vertices of $G$, since otherwise $G$, which is connected, would have a path with more vertices. This finishes the case $j = i + 1$. Now let $j > i + 1$. No vertex strictly between $x_i$ and $x_j$ is adjacent to $x_0$ or to $x_m$, so $Z$ contains all neighbours of $x_0$ and of $x_m$. Let $A$ be the set of all $x_{t-1}$ for which $x_t$ is a neighbour of $x_0$, and $B$ the set of the neighbours of $x_m$. These sets have no common element, by the choice of $i$ and $j$; all elements of $A$ except $x_{j-1}$ and all elements of $B$ lie on $Z$, and so does $x_m$, which is in neither set. So $Z$ has at least $(k - 1) + k + 1 = 2k$ vertices.

*Second case:* there are no such $i$ and $j$. Let $a$ be the largest index of a neighbour of $x_0$ and $b$ the smallest index of a neighbour of $x_m$; then $0 < a \le b < m$. Put $t_0 = a$. As $G$ remains connected without $x_{t_0}$, there is a path $Q_1$ that has only its ends $x_{s_1}$ and $x_{t_1}$ in common with $x_0, \dots, x_m$, with $s_1 < t_0 < t_1$; choose it with $t_1$ as large as possible. As long as $t_i \le b$, choose in the same way a path $Q_{i+1}$ with $s_{i+1} < t_i < t_{i+1}$ and with $t_{i+1}$ as large as possible. Let $Q_r$ be the last of these paths, so that $t_r > b$. By the choice of the numbers $t_i$ the paths have no common inner vertices, and $s_{i+1} \ge t_{i-1}$ for $1 \le i < r$. Let $x_c$ be the first neighbour of $x_0$ after $x_{s_1}$ and $x_d$ the last neighbour of $x_m$ before $x_{t_r}$. The edges $x_0 x_c$ and $x_m x_d$, the paths $Q_1, \dots, Q_r$ and the following pieces of the path $x_0, \dots, x_m$ form a cycle: the piece from $x_0$ to $x_{s_1}$ and the one from $x_{t_r}$ to $x_m$; if $r = 1$, also the one from $x_c$ to $x_d$; if $r \ge 2$, also those from $x_c$ to $x_{s_2}$, from $x_{t_i}$ to $x_{s_{i+2}}$ for $1 \le i \le r - 2$, and from $x_{t_{r-1}}$ to $x_d$. A piece may be a single vertex. On this cycle one way from $x_0$ to $x_m$ uses the paths $Q_i$ with odd $i$ and the other one those with even $i$. The pieces contain all neighbours of $x_0$ and of $x_m$. These are at least $2k - 1$ different vertices, because only $x_a = x_b$ can be a neighbour of both, and $x_0$ and $x_m$ are two more. So the cycle has at least $2k + 1$ vertices. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Dirac for the theorem on the length of cycles in graphs without cut vertices, compare the statement with it and give the place.

## Depends on

- [$k$-vertex-connected graph](connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), for the definition
- [Cycles in a graph](cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md), for the definition
- [Graph with a Hamiltonian cycle](hamiltonian-cycles/has-hamiltonian-cycle.md), for Hamiltonian cycles

## Proof depends on

- [Vertices of the path extracted from a walk](walks-and-distances/walks-and-paths/vertices-of-the-path-extracted-from-a-walk.md), for extracting a path between the same ends

## Related topics

- [Dirac's theorem](hamiltonian-cycles/dirac.md), for the case in which every degree is at least half the number of vertices
- [Longest cycle in a graph](cycles-cycle-lengths-and-cycle-covers/cycle-lengths-and-circumference/is-longest-cycle.md), for the notion of a longest cycle

## Sources

- G. A. Dirac, *Some theorems on abstract graphs*, Proceedings of the London Mathematical Society (3) 2 (1952), 69–81, doi:10.1112/plms/s3-2.1.69 (not read; unverified).
