# Labelled sequences of fixed length

A labelled class $X$ is given here by a finite set $X_n$ for each $n\ge0$, the set of its objects of size $n$; that these objects carry labels is a convention and not a condition on $X_n$. For $k\ge0$, the class $X^{(k)}$ of sequences of length $k$ over $X$ is defined by recursion on $k$:

- $X^{(0)}$ has exactly one object, the empty list, and its size is $0$.
- $X^{(k+1)}$ is the [labelled product](labelled-product.md) of $X$ and $X^{(k)}$, in this order.

The set $X_0$ may be nonempty, so an entry can have size zero.

See [Weak and standard labels on a finite structure](labelled-object.md), [Order-preserving reduction of labels](label-reduction.md), [Sequence construction on a labelled class](labelled-sequence-construction.md) and [Exponential generating function for labelled sequences of fixed length](labelled-sequence-fixed-length-egf.md).

## Remarks

The source's claims beyond the statement above. In size $n$, the weakly labelled entries of a sequence use pairwise disjoint label sets with union $[n]=\{1,\ldots,n\}$, and each entry reduces to a member of $X$.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: Eqs. (4)–(6), p. 101 (label allocation and reduction in the product); §II.2.1, Note II.2 and the sequence construction, p. 102 (iteration, lengths and zero-size condition).
