# Littlestone's theorem for multiclass online learning

Let $C$ be a class of functions $X \to Y$, where the label set $Y$ is nonempty and of any cardinality. A deterministic online learner $A$ maps a finite list of earlier examples in $X \times Y$ and a current instance in $X$ to a label. Its number of mistakes on a finite sequence $(x_1, y_1), \dots, (x_T, y_T)$ is the number of rounds $t$ with

$$
A\big((x_1, y_1), \dots, (x_{t-1}, y_{t-1});\, x_t\big) \ne y_t .
$$

The sequence is realized by $C$ if some $c \in C$ has $c(x_t) = y_t$ for every $t$. The optimal mistake bound $\mathrm{opt}(C) \in \mathbb{N} \cup \{\infty\}$ is the infimum over all deterministic online learners of the supremum of the number of mistakes over the finite sequences realized by $C$, where a supremum over no sequence is $0$. Let $\mathrm{Ldim}(C)$ be the [multiclass Littlestone dimension](multiclass-littlestone-dimension.md) of $C$, with $\mathrm{Ldim}(\emptyset) = 0$. Then

$$
\mathrm{opt}(C) = \mathrm{Ldim}(C),
$$

where both sides may be infinite.

See [Standard optimal algorithm for multiclass online learning](multiclass-standard-optimal-algorithm.md) for a learner that attains $\mathrm{opt}(C)$, and [Adaptive adversaries against deterministic online learners](adaptive-adversaries-against-deterministic-learners.md) for adversaries that choose each example after seeing the learner's earlier predictions.

## Proof sketch

(outline; not compared with the source's proof)

An adversary walking down a complete $d$-tree can always choose the branch label differing from the prediction, forcing $d$ mistakes. Conversely, after a mistake of the [standard optimal algorithm](multiclass-standard-optimal-algorithm.md) on a consistent example, the Littlestone dimension of the version space, if it is finite, drops by at least one: otherwise trees for the true branch and the predicted branch would combine into a deeper tree. If the version space is nonempty and no maximizing branch exists, the dimensions of the nonempty branches have no largest value and the dimension is infinite.

## Sources

- Nick Littlestone, "Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold Algorithm", Machine Learning 2(4), 1988.
- Amit Daniely, Sivan Sabato, Shai Ben-David and Shai Shalev-Shwartz, "Multiclass Learnability and the ERM Principle", Journal of Machine Learning Research, 2015.

## Related topics

- [The Littlestone dimension is the optimal mistake bound](../the-littlestone-dimension-is-the-optimal-mistake-bound.md): two labels.
- [Online classification protocol, mistakes and regret](../../online-classification-protocol-mistakes-and-regret.md)
