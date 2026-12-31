# Semantic cutting planes depth of boundary-expanding parity systems

Let $J$ be a finite set and $n \ge 0$ an integer. For each $j \in J$ let $A_j \subseteq \{1, \dots, n\}$ and $b_j \in \{0,1\}$, and consider the system of equations over $\mathbb{F}_2$

$$
\bigoplus_{i \in A_j} x_i = b_j \qquad (j \in J).
$$

It is written as the CNF formula $F$ in $x_1, \dots, x_n$ that has, for each $j \in J$ and each $z \in \{0,1\}^n$ with $\bigoplus_{i \in A_j} z_i \ne b_j$, the clause that is falsified exactly by the $x$ with $x_i = z_i$ for all $i \in A_j$.

**Theorem.** Let $r \ge 0$ be an integer and $s$ a real number such that $(A_j)_{j \in J}$ is an $(r, s+3)$-[boundary expander](boundary-expander.md). Then every [semantic cutting planes refutation](semantic-cutting-planes-refutation.md) of $F$ of depth $d$ satisfies

$$
rs \le 2d.
$$

That is, $\mathrm{depth}_{\mathrm{sCP}}(F) \ge rs/2$, where $\mathrm{depth}_{\mathrm{sCP}}(F)$ is the least depth of a semantic cutting planes refutation of $F$, read as $\infty$ if there is none.

See [Lifting resolution depth to semantic cutting planes depth](semantic-cutting-planes-depth-lifting.md).

## Proof sketch

For $s \le 0$ the bound is immediate. For $s > 0$ the walk described on the page on lifting is used with a partial assignment under which the equations not yet satisfied keep a boundary expansion with a factor above $3$, in place of one that fixes whole blocks.

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.2, Theorem 5.8, the boundary-expander theorem).
