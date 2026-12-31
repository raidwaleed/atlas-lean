# Sequence construction on a labelled class

A labelled class $X$ is given here by a finite set $X_n$ for each $n\ge0$, the set of its objects of size $n$; that these objects carry labels is a convention and not a condition on $X_n$. Suppose that $X_0=\varnothing$, and for $k\ge0$ let $X^{(k)}$ be the class of [labelled sequences of length $k$](labelled-sequences-of-fixed-length.md) over $X$.

The unrestricted sequence class over $X$ is the disjoint union of the classes $X^{(k)}$ over all $k\ge0$, with the same size on each summand: its objects of size $n$ are the pairs $(k,q)$ with $k\ge0$ and $q$ an object of size $n$ of $X^{(k)}$. There are finitely many of them for each $n$, and they satisfy $k\le n$.

See [Exponential generating function for labelled sequences](labelled-sequence-egf.md).

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009: §II.2.1, Note II.2 and the sequence construction, p. 102 (iteration, lengths and zero-size condition).
