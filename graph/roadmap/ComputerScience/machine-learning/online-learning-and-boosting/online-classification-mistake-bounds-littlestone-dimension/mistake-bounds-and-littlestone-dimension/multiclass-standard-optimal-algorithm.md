# Standard optimal algorithm for multiclass online learning

Let $C$ be a class of functions $X \to Y$ with $Y$ nonempty. The version space $C_S$ after a finite list $S$ of examples in $X \times Y$ is the set of the $c \in C$ with $c(x) = y$ for every example $(x, y)$ of $S$. Given $S$ and an instance $x$, call a label $y$ *maximal* if $\{c \in C_S : c(x) = y\}$ is nonempty and its [multiclass Littlestone dimension](multiclass-littlestone-dimension.md) is at least that of $\{c \in C_S : c(x) = y'\}$ for every label $y'$ for which this set is nonempty.

The *standard optimal algorithm* is the deterministic online learner that, for every list $S$ of earlier examples and every current instance $x$, predicts a fixed maximal label if there is one, and a fixed label of $Y$ otherwise.

**Theorem.** The supremum of its number of mistakes over the finite sequences realized by $C$ is the optimal mistake bound $\mathrm{opt}(C)$ of [Littlestone's theorem for multiclass online learning](multiclass-littlestone-theorem.md). Both may be infinite, and both are $0$ for the empty class.

## Remarks

The result does not depend on which maximal label is chosen, or on the label that is predicted when there is none. When the version space is nonempty and has finite dimension, some label is maximal at every instance. This is not part of the formal statement.
