# Euclidean functions on localizations

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md), which may have zero divisors or only one element, and let $W$ be a well-ordered set. On this page a Euclidean function on $R$ with values in $W$ is a map $\varphi \colon R \setminus \{0\} \to W$ such that for all $a, b \in R$ with $b \ne 0$ there is a $q \in R$ with $a - bq = 0$ or $\varphi(a - bq) < \varphi(b)$. It is not assumed that $\varphi(ab) \ge \varphi(a)$.

Let $\varphi$ be such a function, and let $S \subseteq R$ be a subset that contains $1$ and is closed under multiplication; $0 \in S$ is allowed. The localization $S^{-1}R$ is the ring of the fractions $a/s$ with $a \in R$ and $s \in S$, where $a/s = b/t$ if and only if $u(ta - sb) = 0$ for some $u \in S$. For $y \in S^{-1}R$ with $y \ne 0$ put

$$
\psi(y) = \min \Bigl\{ \varphi(b) : b \in R, \ \frac{b}{1} = vy \text{ for some unit } v \text{ of } S^{-1}R \Bigr\}.
$$

The set on the right is not empty, and $0$ is not among the elements $b$, so $\psi(y)$ is defined. Then $\psi$ is a Euclidean function on $S^{-1}R$ with values in $W$.

## Expansion

Let $x, y \in S^{-1}R$ with $y \ne 0$. Write $x = a/s$, and choose $b \in R$ and a unit $v$ of $S^{-1}R$ with $b/1 = vy$ and $\varphi(b) = \psi(y)$. There is a $q \in R$ such that $r = a - bq$ is $0$ or satisfies $\varphi(r) < \varphi(b)$. Then $x - y \cdot (vq/s) = r/s$. If $r/s \ne 0$, then $r \ne 0$, and $r/1$ is the product of $r/s$ and the unit $s/1$, so $\psi(r/s) \le \varphi(r) < \varphi(b) = \psi(y)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Samuel's article for Euclidean functions on rings of fractions, compare the assumptions and the function with it and give the place.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

None.

## Related topics

- [A natural-number Euclidean function on an integral domain](euclidean-division.md)
- [Ordinal-valued Euclidean norm](minimal-euclidean-norms-and-their-order-types/ordinal-valued-euclidean-norm.md)

## Sources

- P. Samuel, "About Euclidean rings", *Journal of Algebra* 19 (1971), 282–301 (not read; unverified).
- T. Motzkin, "The Euclidean algorithm", *Bulletin of the American Mathematical Society* 55 (1949), 1142–1146 (not read; unverified).
