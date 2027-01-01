# Odd primary action in a cyclic subgroup of index two

Let $G$ be a finite group that is not [nilpotent](../../../commutators-and-engel-conditions/nilpotent-group.md), and let $C=\langle x\rangle$ be a [cyclic subgroup](../../../group-basics/cyclic-subgroup.md) of [index](../../../group-basics/cosets-index-and-normality/subgroup-index.md) two. Put $n=|C|$.

There is an odd [prime](../../../../NumberTheory/primes-primality/prime-number.md) $p$ dividing $n$ with the following property. Write $p^a$ for the largest power of $p$ dividing $n$. There is an integer $r$ such that

$$
txt^{-1}=x^r\quad\text{for every }t\in G\setminus C,\qquad
r\equiv -1\pmod{p^a}.
$$

Thus every element outside $C$ acts by inversion on the subgroup $\langle x^{n/p^a}\rangle$ of order $p^a$. If $n$ is a power of two, including $n=1$, the hypotheses cannot hold.

## Remarks

The assertion is about this primary subgroup, not necessarily all of $C$. For example, let $G=S_3\times\langle z\rangle$ with $z$ of order $5$, and let $x=(c,z)$ with $c$ of order $3$. Then $n=15$, and the elements outside $C$ invert the subgroup of order $3$ and commute with the elements of the subgroup of order $5$. This example is derived here and is not part of the formal statement.

## Proof sketch

Let $Z$ be the [center](../../../group-basics/group-center.md) of $G$. If $G/Z$ were a $2$-group, it would be [nilpotent](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-p-group-is-nilpotent.md), and then $G$ would be [nilpotent](../../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/nilpotent-modulo-a-normal-subgroup-in-the-upper-central-series.md). So an odd prime $p$ divides the order of $G/Z$, by the [order criterion for a finite $p$-group](../../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md). The image of $C$ in $G/Z$ has index $1$ or $2$, so $p$ divides the order $k$ of the image of $x$. Since $k$ divides $n$, $p$ divides $n$.

The subgroup $C$ is [normal](../../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md), so for a fixed $t\in G\setminus C$ there is an integer $r$ with $txt^{-1}=x^r$. Every element outside $C$ is $tc$ with $c\in C$, and $c$ commutes with $x$, so the same $r$ serves for all of them. Since $t^2\in C$, we get $x^{r^2}=x$, so $n$ divides $(r-1)(r+1)$.

The element $x^{r+1}$ commutes with $x$, and $tx^{r+1}t^{-1}=x^{r^2+r}=x^{r+1}$. So it lies in $Z$, and $k$ divides $r+1$. Hence $p$ divides $r+1$, and since $p$ is odd, it does not divide $r-1$. As $p^a$ divides $(r-1)(r+1)$, it divides $r+1$, by [distributing a prime power between two factors](../../../../Algebra/divisibility-and-gcd/distributing-a-prime-power-between-two-factors/statement.md). An element $y$ of $\langle x^{n/p^a}\rangle$ has $y^{p^a}=1$, so $tyt^{-1}=y^r=y^{-1}$.

## Sources

This lemma is derived here. The cyclic subgroup, index and nilpotency conventions are those linked above.
