# Slice rank of a diagonal tensor over a field

Let $K$ be a field, let $m \ge 2$ be an integer, and let $A$ be a finite set. A *slice* is a function $A^m \to K$ of the form

$$(x_1, \dots, x_m) \longmapsto f(x_i)\, g(x_1, \dots, x_{i-1}, x_{i+1}, \dots, x_m)$$

with an index $i$ with $1 \le i \le m$ and functions $f \colon A \to K$ and $g \colon A^{m-1} \to K$. The *slice rank* of a function $T \colon A^m \to K$ is the least integer $r \ge 0$ for which $T$ is a sum of $r$ slices.

Let $c \colon A \to K$ be a function, and let $T(x_1, \dots, x_m) = c(x_1)$ if $x_1 = \dots = x_m$, and $T(x_1, \dots, x_m) = 0$ otherwise. Then the slice rank of $T$ is the number of the elements $a \in A$ with $c(a) \ne 0$.

## Expansion

Every $a \in A$ with $c(a) \ne 0$ contributes one slice, so the slice rank is at most this number. For the other inequality one restricts $T$ to the elements with $c(a) \ne 0$, which does not increase the slice rank. So let $c(a) \ne 0$ for all $a \in A$. For $m = 2$ all columns of a sum of $r$ slices lie in the span of at most $r$ functions of the first variable, whereas the nonzero diagonal gives $|A|$ independent columns, so $r \ge |A|$. Let $m \ge 3$, let the claim hold for $m - 1$, and let $T$ be a sum of $r$ slices, $s$ of them with $i = m$ and functions $f_1, \dots, f_s$ of $x_m$. If $s \ge |A|$, then $r \ge |A|$. Otherwise the functions $h \colon A \to K$ with $\sum_{a \in A} f_j(a) h(a) = 0$ for all $j$ form a vector space of dimension at least $|A| - s$. This space contains a function $h$ with at least $|A| - s$ nonzero values: a matrix whose rows are $|A| - s$ linearly independent elements of the space has an invertible square submatrix of this size, and so some linear combination of its rows is $1$ at $|A| - s$ places. Multiply $T$ by $h(x_m)$ and sum over $x_m \in A$. The result is a diagonal function of $m - 1$ variables with the values $c(a) h(a)$, and it is a sum of $r - s$ slices. By induction $r - s \ge |A| - s$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the notes of Tao and Sawin on the slice rank of tensors for the slice rank of a diagonal tensor, compare the statement with them and give the place.

## Depends on

- [Field](../../Algebra/rings-and-fields/field.md), for $K$

## Proof depends on

- [Rank of a matrix](../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md), for the case $m = 2$
- [Cardinal ranks of the image and kernel](../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md), for the dimension of the space of the functions $h$
- [A matrix of rank k has an invertible k × k submatrix](../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-is-unit-det-submatrix-of-rank-eq.md), for the invertible submatrix
- [Rank from the row span](../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank-from-the-row-span.md), for the rank of the matrix with $|A|-s$ independent rows

## Related topics

- [Blasiak et al.: slice rank obstructs the group-theoretic approach over bounded-exponent abelian groups](../../TheoryOfComputation/algebraic-complexity/laser-method-and-tensor-barriers/bccgnsu-group-barrier.md)

## Sources

- T. Tao and W. Sawin, *Notes on the slice rank of tensors*, 2016 (not read; unverified).
