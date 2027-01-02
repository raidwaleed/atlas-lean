# Counting the answers of an acyclic conjunctive query without projection

Let $Q$ be a [conjunctive query](../../conjunctive-queries/query.md) with body atoms $R_1(\bar u_1), \dots, R_m(\bar u_m)$, $m \ge 1$, whose entries are variables or constants. Suppose that $Q$ has no projection: its head lists each variable of the body exactly once and contains nothing else. Let $V_i$ be the set of variables of $\bar u_i$. Suppose that $Q$ is acyclic, and let $T$ be a [join tree](../../join-processing/has-join-tree.md) of it: a tree with the nodes $1, \dots, m$, one for each body atom, also when two atoms have the same relation symbol, such that $V_i \cap V_j \subseteq V_k$ whenever $k$ lies on the path from $i$ to $j$. Choose a root $r$ of $T$.

Let $D$ be a finite database. For each $i$ let $J_i$ be the finite set of the maps $\mu$ from $V_i$ to values for which $\mu(\bar u_i)$, with constants left fixed, is a tuple of the relation $R_i$ in $D$. Define integers $w_i(\mu)$ for $\mu \in J_i$ from the leaves to the root by

$$w_i(\mu) = \prod_{c \text{ child of } i} \;\; \sum_{\substack{\nu \in J_c \\ \nu = \mu \text{ on } V_c \cap V_i}} w_c(\nu),$$

where an empty product is $1$ and an empty sum is $0$. Then the number of [answers](../../conjunctive-queries/answers-2.md) of $Q$ on $D$ is

$$|Q(D)| = \sum_{\mu \in J_r} w_r(\mu).$$

If for each node $c \ne r$ with parent $p$ the maps in $J_c$ are given in groups by their restriction to $V_c \cap V_p$, and for each map in $J_p$ it is known which group belongs to it, or that there is none, then all these numbers are found with at most $\sum_{i=1}^m |J_i|$ additions and at most $\sum_{c \ne r} |J_{p(c)}|$ multiplications of integers, where $p(c)$ is the parent of $c$. For a fixed query this is $O(|D|)$ operations, where $|D|$ is the number of tuples in $D$.

## Expansion

By induction from the leaves, $w_i(\mu)$ is the number of maps on the variables of the subtree below $i$ that extend $\mu$ and satisfy all atoms of that subtree. The step uses the join tree: two children of $i$ have in common, in their whole subtrees, only variables of $V_i$, and the subtree of a child $c$ meets $V_i$ only in $V_c \cap V_i$. So an extension of $\mu$ consists of independent choices, one for each child, and the numbers multiply. At the root this counts the maps on all variables that satisfy the body, and without projection different maps give different answers. The sum over a group is computed once and used for every $\mu$ that needs it. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Pichler and Skritek for the counting algorithm for acyclic conjunctive queries without existential variables, compare the recursion and the bound on the number of operations with it and give the place.

## Depends on

- [Query](../../conjunctive-queries/query.md)
- [Answers](../../conjunctive-queries/answers-2.md)
- [Join tree](../../join-processing/has-join-tree.md)

## Proof depends on

- [Conjunctive query answers as a projection of a join](../../join-processing/conjunctive-query-answers-as-a-projected-join.md)

## Sources

- R. Pichler and S. Skritek, "Tractable counting of the answers to conjunctive queries", *Journal of Computer and System Sciences* 79 (2013), 984–1001 (not read; unverified).
