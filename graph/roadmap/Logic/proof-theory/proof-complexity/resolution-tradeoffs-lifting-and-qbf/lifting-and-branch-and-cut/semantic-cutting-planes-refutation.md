# Semantic cutting planes refutation

Let $n \ge 0$ be an integer. For $a \in \mathbb{R}^n$ and $b \in \mathbb{R}$ let

$$
H_{a,b} = \Bigl\{x \in \mathbb{R}^n : \sum_{i=1}^n a_i (2x_i - 1) \ge b\Bigr\}.
$$

These sets are called halfspaces here. They are the closed halfspaces of $\mathbb{R}^n$ and, for $a = 0$, the whole space and the empty set.

Let $\mathcal{B}$ be a set of subsets of $\{0,1\}^n$. A **semantic cutting planes derivation** of a halfspace $H$ from $\mathcal{B}$ is a finite tree whose nodes $u$ carry halfspaces $H_u$, with $H$ at the root, such that

- for each leaf $u$ there is a $B \in \mathcal{B}$ with $H_u \cap \{0,1\}^n \subseteq B$;
- each other node $u$ has two children $v, w$, and $H_u \cap \{0,1\}^n \subseteq H_v \cup H_w$.

Its depth is the number of edges on a longest branch.

A **semantic cutting planes refutation** of $\mathcal{B}$ is a derivation of $\mathbb{R}^n$ from $\mathcal{B}$. A refutation of a CNF formula $F$ in $n$ variables is a refutation of the set of all $C^{-1}(0)$ with $C \in F$, where $C^{-1}(0)$ is the set of assignments that falsify the clause $C$.

## Remarks

The source's claims beyond the statement above. In place of a tree the source takes a directed acyclic graph of fan-out at most $2$ with a unique source node, which carries $\mathbb{R}^n$. Unfolding such a graph into a tree does not change the length of its longest path.

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.1).
