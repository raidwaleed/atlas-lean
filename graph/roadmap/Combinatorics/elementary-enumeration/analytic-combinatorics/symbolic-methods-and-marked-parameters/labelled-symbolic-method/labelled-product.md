# Labelled product of two classes

A labelled class $X$ is given here by a finite set $X_n$ for each $n\ge0$, the set of its objects of size $n$; that these objects carry the labels $0,\ldots,n-1$ is a convention and not a condition on $X_n$.

For labelled classes $X$ and $Y$, the objects of size $n$ of their labelled product are the triples $(A,x,y)$ with

$$A\subseteq\{0,\ldots,n-1\},\qquad x\in X_{|A|},\qquad y\in Y_{n-|A|}.$$

Both $A=\varnothing$ and $A=\{0,\ldots,n-1\}$ are allowed.

See [Labelled combinatorial class](labelled-class.md), [Weak and standard labels on a finite structure](labelled-object.md), [Order-preserving reduction of labels](label-reduction.md) and [Counts in a labelled product](labelled-product-count.md).

## Remarks

The source's claims beyond the statement above. The source numbers the labels from $1$: its label $j$ is $j-1$ here. A size-$n$ member of the labelled product consists of two weakly labelled components in a specified order. Their label sets are disjoint and together exhaust $[n]=\{1,\ldots,n\}$. Reducing the first component gives a member of $X$, and reducing the second a member of $Y$.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: Definition II.3 and Eqs. (4)–(6), p. 101 (ordered pairs and their label allocation); §II.1, p. 98 (size zero and empty labels).
