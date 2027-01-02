# Johnson's bound for packing numbers by nested integer parts

Let $v$, $k$ and $t$ be integers with $v \ge k \ge t \ge 1$, and let $D(v, k, t)$ be the [packing number](packing-and-covering-numbers.md): the largest number of different subsets with $k$ elements of a set with $v$ elements such that every subset with $t$ elements is contained in at most one of them. Then

$$D(v, k, t) \le \left\lfloor \frac{v}{k} \left\lfloor \frac{v - 1}{k - 1} \left\lfloor \cdots \left\lfloor \frac{v - t + 1}{k - t + 1} \right\rfloor \cdots \right\rfloor \right\rfloor \right\rfloor,$$

with one factor $(v - i)/(k - i)$ for each integer $i$ with $0 \le i \le t - 1$; for $t = 1$ the right-hand side is $\lfloor v / k \rfloor$.

The [Hamming distance](../../../InformationTheory/error-correcting-codes/hamming-space-bounds/triangle-inequality-for-hamming-distance.md) of the characteristic vectors of two sets $A$ and $B$ with $k$ elements each is $2(k - |A \cap B|)$. So $D(v, k, t)$ is also the largest number of different binary words of length $v$ with exactly $k$ ones such that any two different words have Hamming distance at least $2(k - t + 1)$, and the bound holds for these constant-weight codes.

## Expansion

Use induction on $t$. For $t = 1$ the blocks are pairwise disjoint, so there are at most $v/k$ of them. Let $t \ge 2$. For a point $x$ take the blocks that contain $x$, and remove $x$ from each of them. This gives a packing with the parameters $(v - 1, k - 1, t - 1)$, so at most $D(v - 1, k - 1, t - 1)$ blocks contain $x$. Counting the pairs of a block and a point in it gives $k \, D(v, k, t) \le v \, D(v - 1, k - 1, t - 1)$. Since $D(v, k, t)$ is an integer, the bound follows from the induction hypothesis. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Johnson's article for the recursive bound for binary words of constant weight, compare the statement with it and give the place.

## Depends on

- [Packing designs, covering designs and their numbers](packing-and-covering-numbers.md)
- [Triangle inequality for Hamming distance](../../../InformationTheory/error-correcting-codes/hamming-space-bounds/triangle-inequality-for-hamming-distance.md), for the Hamming distance

## Proof depends on

None.

## Related topics

- [Schönheim's bound for covering numbers](schonheim-bound.md)

## Sources

- S. M. Johnson, *A new upper bound for error-correcting codes*, IRE Transactions on Information Theory 8 (1962), 203–207 (not read; unverified).
