# Monge arrays and the optimality of the northwest-corner rule

Let $m, n \ge 1$ be integers and let $c = (c_{ij})$ be a real $m \times n$ array. It is a *Monge array* if

$$c_{ij} + c_{kl} \le c_{il} + c_{kj} \qquad \text{whenever } 1 \le i < k \le m \text{ and } 1 \le j < l \le n.$$

Let $a \in \mathbb{R}^m$ and $b \in \mathbb{R}^n$ have nonnegative entries with $\sum_{i=1}^m a_i = \sum_{j=1}^n b_j$. A *transportation plan* for $(a, b)$ is a real $m \times n$ matrix $x$ with nonnegative entries, row sums $\sum_{j=1}^n x_{ij} = a_i$ and column sums $\sum_{i=1}^m x_{ij} = b_j$. Its cost is $\sum_{i=1}^m \sum_{j=1}^n c_{ij} x_{ij}$. The *northwest-corner rule* fills the cells row by row, and each row from left to right, by

$$x_{ij} = \min \Bigl( a_i - \sum_{l < j} x_{il}, \; b_j - \sum_{k < i} x_{kj} \Bigr),$$

where an empty sum is $0$: each cell receives as much as the supply left in its row and the demand left in its column allow. The result is a transportation plan for $(a, b)$, called the northwest-corner plan.

The following are equivalent.

1. $c$ is a Monge array.
2. For all $a \in \mathbb{R}^m$ and $b \in \mathbb{R}^n$ with nonnegative entries and $\sum_i a_i = \sum_j b_j$, the northwest-corner plan has the least cost among all transportation plans for $(a, b)$.

## Expansion

Put $S_i = a_1 + \dots + a_i$ and $T_j = b_1 + \dots + b_j$. By induction over the cells, $x_{ij}$ is the length of the intersection of the intervals $(S_{i-1}, S_i]$ and $(T_{j-1}, T_j]$. So the northwest-corner plan has the row and column sums $a$ and $b$, and its sum over the first $i$ rows and the first $j$ columns is $\min(S_i, T_j)$, which is an upper bound for this sum in every transportation plan. Summation by parts writes the cost of the northwest-corner plan minus the cost of another plan as the sum, over $i < m$ and $j < n$, of the difference of these partial sums times $c_{ij} + c_{i+1,j+1} - c_{i,j+1} - c_{i+1,j}$. In a Monge array the second factor is never positive, so the first condition gives the second one. For the converse take supply $1$ in the rows $i < k$ and demand $1$ in the columns $j < l$, and $0$ elsewhere. The northwest-corner plan then ships from $i$ to $j$ and from $k$ to $l$, and the comparison with the plan that ships from $i$ to $l$ and from $k$ to $j$ is the Monge inequality. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hoffman's article for the theorem on the greedy solution of transportation problems, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. J. Hoffman, *On simple linear programming problems*, in: V. Klee (ed.), Convexity, Proceedings of Symposia in Pure Mathematics 7, American Mathematical Society, 1963, 317–327 (not read; unverified).
- R. E. Burkard, B. Klinz and R. Rudolf, *Perspectives of Monge properties in optimization*, Discrete Applied Mathematics 70 (1996), 95–161 (not read; unverified).
