# Schönheim's bound for covering numbers

Let $v$, $k$ and $t$ be integers with $v \ge k \ge t \ge 1$, and let $C(v, k, t)$ be the [covering number](packing-and-covering-numbers.md): the smallest number of different subsets with $k$ elements of a set with $v$ elements such that every subset with $t$ elements is contained in at least one of them. Then

$$C(v, k, t) \ge \left\lceil \frac{v}{k} \left\lceil \frac{v - 1}{k - 1} \left\lceil \cdots \left\lceil \frac{v - t + 1}{k - t + 1} \right\rceil \cdots \right\rceil \right\rceil \right\rceil,$$

with one factor $(v - i)/(k - i)$ for each integer $i$ with $0 \le i \le t - 1$; for $t = 1$ the right-hand side is $\lceil v / k \rceil$.

## Expansion

Use induction on $t$. For $t = 1$ the blocks cover all $v$ points, and each block has $k$ points, so there are at least $v/k$ blocks. Let $t \ge 2$. For a point $x$ take the blocks that contain $x$, and remove $x$ from each of them. This gives a covering with the parameters $(v - 1, k - 1, t - 1)$, because a set of $t - 1$ other points together with $x$ is contained in a block. So at least $C(v - 1, k - 1, t - 1)$ blocks contain $x$. Counting the pairs of a block and a point in it gives $k \, C(v, k, t) \ge v \, C(v - 1, k - 1, t - 1)$. Since $C(v, k, t)$ is an integer, the bound follows from the induction hypothesis. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Schönheim's article for the lower bound for coverings, compare the statement with it and give the place.

## Depends on

- [Packing designs, covering designs and their numbers](packing-and-covering-numbers.md)

## Proof depends on

None.

## Related topics

- [Johnson's bound for packing numbers by nested integer parts](johnson-bound-for-packing-numbers.md)

## Sources

- J. Schönheim, *On coverings*, Pacific Journal of Mathematics 14 (1964), 1405–1411 (not read; unverified).
