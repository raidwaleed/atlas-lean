# Order-preserving expansion of labels

Let $S$ be a finite subset of a linearly ordered set, and put $n=|S|$. The order-preserving expansion onto $S$ is the unique increasing bijection $\{0,\ldots,n-1\}\to S$. It sends $j$ to the element of $S$ that has exactly $j$ elements of $S$ below it. For $n=0$ both sets are empty.

See [Weak and standard labels on a finite structure](labelled-object.md) and [Order-preserving reduction of labels](label-reduction.md).

## Remarks

The source's claims beyond the statement above. The source numbers the labels from $1$. For a standard-labelled object of size $n$ and an $n$-element set $S\subseteq\mathbb Z$, expansion onto $S$ replaces label $j$ by the $j$th smallest element of $S$. Reduction from $S$ uses the inverse bijection.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: §II.2.1, pp. 100–101 (reduction and expansion).
