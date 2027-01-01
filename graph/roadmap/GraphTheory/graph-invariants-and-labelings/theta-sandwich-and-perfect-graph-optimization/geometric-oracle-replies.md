# Reply types for geometric oracle queries

The form of a reply to a [geometric oracle query](geometric-oracle-query.md) depends on its problem. Every vector returned in dimension $n$ belongs to $\mathbb Q^n$.

- **Strong separation:** a membership flag or a separating vector.
- **Strong optimization:** an emptiness flag, a maximizing point or a recession direction, with the two vector alternatives distinguished.
- **Weak membership:** a yes or no answer.
- **Weak optimization:** an empty-inner-set flag or an approximate maximizing point.

These are the possible formats, independently of whether the reply is correct.

## Sources

- R. O'Donnell, CMU 15-859E Lecture 9 (Fall 2011), Definitions 9.3-9.4 and Theorems 9.7 and 9.9 (strong separation, weak membership, weak optimization).
- M. Grotschel, L. Lovasz, A. Schrijver, "Geometric Algorithms and Combinatorial Optimization", Springer (1988).
