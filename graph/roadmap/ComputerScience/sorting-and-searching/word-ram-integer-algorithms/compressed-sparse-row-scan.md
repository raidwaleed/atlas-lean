# Scanning one compressed sparse row on the word RAM

Let $G$ be a directed multigraph on the vertices $0,\ldots,n-1$, with $n$ a natural number. Each row $G_v$ lists the outgoing arcs of $v$ in order as pairs of a target vertex and a natural weight, allowing zero weights and repeated pairs. Let $L$ be the [word count](compressed-sparse-row-word-count.md) of its [compressed-sparse-row encoding](compressed-sparse-row-graph-encoding.md).

Let the word width $w$ in bits and the number of memory cells $S$ be functions from $\mathbb N$ to $\mathbb N$ satisfying

$$
r \le S(r) \le 2^{w(r)} \qquad \text{for every } r \in \mathbb N.
$$

Assume that each number in the encoding is strictly less than $2^{w(L)}$. On the [word RAM](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md), put the encoding in cells $0$ through $L-1$ as unsigned $w(L)$-bit words. Set the rest of the $S(L)$ cells, all registers and the program counter to zero.

Choose a vertex $u$ and let $d=|G_u|$ be its out-degree, counting multiplicities. There is no such query when $n=0$. The scan below takes $u$ as a literal in the program. Write $R_i$ for register $i$ and $M[a]$ for the cell at unsigned address $a$. The scan uses $R_2$ as a countdown and $R_3$ as a cursor, with register arithmetic modulo $2^{w(L)}$.

1. **Setup.** Set $R_0$ to $u$ and $R_4$ to $1$. Add $R_4$ to $R_0$ and load $M[R_0]$ into $R_1$. Add $R_4$ to $R_0$ again and load $M[R_0]$ into $R_2$. Load $M[R_3]$ into $R_3$, then add $R_4$ twice and $R_1$ twice to $R_3$, one addition at a time. Subtract $R_1$ from $R_2$.
2. **Guard.** Test $R_2$ and branch just past the program if it is zero, or to the next instruction otherwise.
3. **Read an arc.** Load $M[R_3]$ into $R_5$ and add $R_4$ to $R_3$. Load $M[R_3]$ into $R_6$ and add $R_4$ to $R_3$ again. Subtract $R_4$ from $R_2$. Branch back to the guard on either outcome of testing $R_4$.

The program [halts](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/run-exact.md) after exactly $13+7d$ successful instructions. For $d=0$ this costs $13$ instructions: twelve for setup and one for the final test.

For each zero-based index $0 \le k < d$, the first $12+7(k+1)$ instructions of the run execute successfully. At that point the unsigned values in registers $5$ and $6$ are respectively the target and weight of entry $k$ in $G_u$. Thus repeated entries appear separately in row order.

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed., MIT Press, 2009 (not read; unverified).
- R. E. Tarjan, *Data Structures and Network Algorithms*, SIAM, 1983 (not read; unverified).
