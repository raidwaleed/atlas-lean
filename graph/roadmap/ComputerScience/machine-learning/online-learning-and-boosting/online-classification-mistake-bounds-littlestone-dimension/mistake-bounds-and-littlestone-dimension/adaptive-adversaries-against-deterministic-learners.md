# Adaptive adversaries against deterministic online learners

Let $C$ be a class of functions $X \to Y$ and let $A$ be a deterministic online learner, a function that maps a finite list of earlier examples in $X \times Y$ and a current instance in $X$ to a label in $Y$. An *adaptive adversary* is a function that maps the finite list of the learner's earlier predictions to the next example in $X \times Y$. In the play of the two, round $t = 1, 2, \dots$ goes as follows: the adversary's function gives $(x_t, y_t)$ from the predictions $\hat y_1, \dots, \hat y_{t-1}$, the learner sees $x_t$ and predicts

$$
\hat y_t = A\big((x_1, y_1), \dots, (x_{t-1}, y_{t-1});\, x_t\big),
$$

and then $y_t$ is revealed. The number of mistakes in a play of $T \ge 0$ rounds is the number of $t \le T$ with $\hat y_t \ne y_t$. The play is realized by $C$ if some $c \in C$ has $c(x_t) = y_t$ for every $t \le T$.

**Theorem.** The supremum of the number of mistakes over all adaptive adversaries and all $T \ge 0$ for which the play of $T$ rounds is realized by $C$ is equal to the supremum of the number of mistakes of $A$ over the fixed finite sequences of examples realized by $C$. Both are taken in $\mathbb{N} \cup \{\infty\}$, and a supremum over nothing is $0$.

## Remarks

The adversary may be built from the learner, so it can compute the prediction of the current round as well. As the theorem holds for every $A$, the optimal mistake bound of [Littlestone's theorem for multiclass online learning](multiclass-littlestone-theorem.md) is the same when the examples come from adaptive adversaries. This is not part of the formal statement.
