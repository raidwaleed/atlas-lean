# Symmetric polymatrix game

A [polymatrix game](polymatrix-game.md) with players $I$, strategy sets $S_i$ and cost matrices $C_{ij}$ is *symmetric* if

$$
C_{ij}(a, b) = C_{ji}(b, a)
$$

for all distinct players $i$ and $j$ and all $a \in S_i$ and $b \in S_j$: the interaction of any two players costs both of them the same.

## Sources

- Elena B. Janovskaja, "Equilibrium Points in Polymatrix Games", Litovskii Matematicheskii Sbornik, 1968.
- Joseph T. Howson Jr., "Equilibria of Polymatrix Games", Management Science, 1972.
- Yang Cai and Constantinos Daskalakis, "On Minmax Theorems for Multiplayer Games", Proceedings of the 22nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2011), 2011, Section 4 (coordination polymatrix games, $A^{u,v} = (A^{v,u})^{\mathsf T}$; stated there for payoffs, whose negatives are the costs here).
