# Graceful labellings of complete graphs

Let $n \ge 1$ be an integer and let $K_n$ be the complete graph with $n$ vertices, which has $m = n(n - 1)/2$ edges. A [graceful labelling](graceful-labellings-and-parity.md) of $K_n$ is an injective map $f$ from its vertices to $\{0, 1, \dots, m\}$ such that the numbers $|f(u) - f(v)|$ for the $m$ unordered pairs $\{u, v\}$ of different vertices are $1, 2, \dots, m$ in some order.

Then $K_n$ has a graceful labelling if and only if $n \le 4$.

## Expansion

For $n = 1, 2, 3, 4$ the labels $0$; $0, 1$; $0, 1, 3$; and $0, 1, 4, 6$ give graceful labellings. Let $n \ge 5$, so that $m \ge 10$, and suppose that there is a graceful labelling. No two pairs of labels have the same difference. The difference $m$ requires the labels $0$ and $m$. The difference $m - 1$ then requires the label $1$ or the label $m - 1$; replacing every label $a$ by $m - a$ if necessary, let $1$ be a label. Next, the difference $m - 2$ can only come from the pairs $0, m - 2$; $1, m - 1$; or $2, m$. Each of the labels $m - 1$ and $2$ would repeat a difference that is already there, so $m - 2$ is a label. The differences of the labels $0, 1, m - 2, m$ are $1, 2, m - 3, m - 2, m - 1, m$, and $m - 4$ is not among them. The difference $m - 4$ requires the label $4$, because each of the labels $m - 4$, $m - 3$, $2$, $3$ and $m - 1$ would repeat a difference. So $0, 1, 4, m - 2, m$ are labels. If $m = 10$, the difference $4$ occurs for the pair $0, 4$ and for the pair $4, 8$, a contradiction. If $m > 10$, then $m \ge 15$, and the difference $m - 5$ does not occur among these five labels. It requires another label among $m - 5$, $m - 4$, $2$, $m - 3$, $3$, $m - 1$ and $5$, and each of these would repeat a difference, again a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the chapter of Golomb for the complete graphs that are graceful, compare the statement with it and give the place.

## Depends on

- [Graceful labellings and Rosa's parity condition](graceful-labellings-and-parity.md)

## Proof depends on

None.

## Related topics

- [Optimal Golomb rulers with 3 to 11 marks](../../../Combinatorics/additive-combinatorics/sidon-sets-difference-sets/golomb-rulers/optimal-golomb-length-three-to-eleven.md), for the least largest label when only different differences are required

## Sources

- S. W. Golomb, "How to number a graph", in *Graph Theory and Computing* (R. C. Read, ed.), Academic Press, New York, 1972, 23–37 (not read; unverified).
