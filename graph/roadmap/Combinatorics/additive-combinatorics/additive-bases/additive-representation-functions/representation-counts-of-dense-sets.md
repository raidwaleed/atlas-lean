# Representation counts of sets that grow faster than the square root

Let $A$ be a set of nonnegative integers. For a positive integer $x$ let $A(x)$ be the number of elements of $A$ that are at most $x$, and for a nonnegative integer $n$ let $r(n)$ be the number of ordered pairs $(a, b) \in A \times A$ with $a + b = n$. If

$$\limsup_{x \to \infty} \frac{A(x)}{\sqrt{x}} = \infty,$$

then the function $r$ is unbounded.

## Expansion

The $A(x)^2$ ordered pairs of elements of $A$ that are at most $x$ have sums among the $2x + 1$ integers $0, 1, \dots, 2x$. So some $n \le 2x$ has $r(n) \ge A(x)^2/(2x + 1) \ge A(x)^2/(3x)$, and the right side is unbounded in $x$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Halberstam and Roth for the relation between the counting function of a set and its number of representations as sums of two elements, compare the statement with it and give the place.

## Depends on

- [Ordered representation count](ordered-representation-count.md), for the function $r$

## Proof depends on

None.

## Sources

- H. Halberstam and K. F. Roth, *Sequences*, volume I, Oxford University Press, 1966 (not read; unverified).
