# Selmer's formula for the number of gaps

Let $S$ be a [numerical semigroup](basic/is-numerical-semigroup.md), that is, a set of integers $\ge 0$ that contains $0$, is closed under addition and lacks only finitely many integers $\ge 0$; the missing ones are its [gaps](basic/gaps.md). Let $a \in S$ be positive. For $0 \le i < a$ let $w_i$ be the least element of $S$ that is congruent to $i$ modulo $a$. Then the number of gaps of $S$ is

$$\frac{1}{a} \sum_{i=0}^{a-1} w_i - \frac{a - 1}{2}.$$

## Expansion

Write $w_i = k_i a + i$ with an integer $k_i \ge 0$. As $a \in S$, the elements of $S$ that are congruent to $i$ modulo $a$ are $w_i, w_i + a, w_i + 2a, \dots$, so the gaps in this class are the $k_i$ numbers $i, i + a, \dots, i + (k_i - 1) a$. The number of gaps is the sum of the numbers $k_i = (w_i - i)/a$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Selmer's article for the formula for the number of integers that are not represented, compare the statement with it and give the place.

## Depends on

- [Is Numerical Semigroup](basic/is-numerical-semigroup.md)
- [Gaps](basic/gaps.md)

## Proof depends on

None.

## Related topics

- [Brauer–Shockley formula for the Frobenius number](frobenius-numbers-of-compound-sequences/frobenius-eq-max-apery-sub.md)

## Sources

- E. S. Selmer, "On the linear diophantine problem of Frobenius", *Journal für die reine und angewandte Mathematik* 293/294 (1977), 1–17 (not read; unverified).
