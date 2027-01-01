# Multiclass Littlestone dimension

Let $C$ be a class of functions $X \to Y$, where $X$ and $Y$ are sets of any cardinality. A *complete mistake tree* of depth $d \ge 0$ has a node for every binary word $u$ of length less than $d$, and each node carries an instance $x_u \in X$ and two distinct labels $y_{u0} \ne y_{u1}$ in $Y$, one for each of the two branches that leave it. For $d > 0$ the empty word is the root, and the branch $b \in \{0, 1\}$ leads from $u$ to $ub$. The class $C$ *realizes* the tree if for every binary word $b_1 b_2 \dots b_d$ some $c \in C$ satisfies

$$
c(x_u) = y_{u b_k}, \quad u = b_1 \dots b_{k-1}, \qquad \text{for } k = 1, \dots, d,
$$

that is, if some function of the class gives every instance on the path the label of the branch that the path takes there. The tree of depth $0$ has no node, and $C$ realizes it exactly when $C$ is nonempty.

The *multiclass Littlestone dimension* $\mathrm{Ldim}(C) \in \mathbb{N} \cup \{\infty\}$ is the supremum of the depths of the complete mistake trees that $C$ realizes. It is $0$ for the empty class, which realizes no tree.

## Remarks

For $Y = \{0, 1\}$ and nonempty $C$ this is the dimension of [The Littlestone dimension is the optimal mistake bound](../the-littlestone-dimension-is-the-optimal-mistake-bound.md): the two labels at a node are then $0$ and $1$ in some order, and the branches can be renamed after them. For the empty class that page sets the value $-1$ instead of $0$. This is not part of the definition.

For nonempty $Y$, see [Littlestone's theorem for multiclass online learning](multiclass-littlestone-theorem.md) for its meaning as an optimal number of mistakes.

## Sources

- Nick Littlestone, "Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold Algorithm", Machine Learning 2(4), 1988.
- Amit Daniely, Sivan Sabato, Shai Ben-David and Shai Shalev-Shwartz, "Multiclass Learnability and the ERM Principle", Journal of Machine Learning Research, 2015.
