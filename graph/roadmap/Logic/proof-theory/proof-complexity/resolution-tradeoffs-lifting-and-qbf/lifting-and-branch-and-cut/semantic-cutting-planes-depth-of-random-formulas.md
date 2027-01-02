# Semantic cutting planes depth of random k-XOR and k-CNF formulas

Let $k \ge 1$, $n \ge k$ and $m \ge 0$ be integers.

- A random $k$-XOR formula with $m$ constraints on $n$ variables is the CNF formula of a system of $m$ equations $\bigoplus_{i \in A_j} x_i = b_j$, $1 \le j \le m$, written in clauses as in [Semantic cutting planes depth of boundary-expanding parity systems](semantic-cutting-planes-depth-of-parity-systems.md). The sets $A_j$ are independent and uniform among the $k$-element subsets of $\{1, \dots, n\}$, and the $b_j$ are independent uniform bits, independent of the sets.
- A random $k$-CNF formula with $m$ constraints on $n$ variables consists of $m$ clauses, drawn independently and uniformly from the $2^k \binom{n}{k}$ clauses with $k$ distinct variables.

**Theorem.** For every integer $k \ge 6$ there are real numbers $C, c > 0$ such that the following holds for random $k$-XOR formulas and for random $k$-CNF formulas with $m = \lceil Cn \rceil$ constraints on $n$ variables. With probability tending to $1$ as $n \to \infty$, the formula is unsatisfiable and every [semantic cutting planes refutation](semantic-cutting-planes-refutation.md) of it has depth at least $cn$.

## Expansion

- Compare the random models, the choice of $m$ and the lower bound with Theorem 5.15 of the source.
- Show that for $k \ge 6$ and $m = \lceil Cn \rceil$ there are $\delta, s > 0$ such that the constraint-variable graph of a random $k$-XOR formula is a $(\lfloor \delta n \rfloor, s+3)$-boundary expander with probability tending to $1$.
- Pass from $k$-XOR to $k$-CNF: a clause with $k$ distinct variables is one of the clauses of a parity equation in the same variables.

## Depends on

- [Semantic cutting planes refutation](semantic-cutting-planes-refutation.md)
- [Semantic cutting planes depth of boundary-expanding parity systems](semantic-cutting-planes-depth-of-parity-systems.md)

## Proof depends on

- [Boundary expansion of a system of equations](boundary-expander.md)
- [Semantic cutting planes depth of boundary-expanding parity systems](semantic-cutting-planes-depth-of-parity-systems.md)

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.4, Theorem 5.15 for random formulas).
