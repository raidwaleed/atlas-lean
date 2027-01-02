# Lower bound for the number of systems of distinct representatives

Let $n \ge 1$ and $r \ge 1$ be integers, and let $(A_1, \dots, A_n)$ be a family of finite sets, each with at least $r$ elements. Sets with different indices may be equal. A system of distinct representatives of the family is an injective map $f$ on $\{1, \dots, n\}$ with $f(i) \in A_i$ for all $i$. Suppose that the family has at least one system of distinct representatives.

Then the number of its systems of distinct representatives is at least

$$r! \quad \text{if } r \le n, \qquad \frac{r!}{(r - n)!} \quad \text{if } r \ge n.$$

## Expansion

Use induction on $n$; for $n = 1$ there are $|A_1| \ge r$ systems. Let $n \ge 2$, and write $A(J)$ for the union of the sets $A_i$ with $i \in J$. First suppose that $|A(J)| > |J|$ for every nonempty proper subset $J$ of the index set. Choose any of the at least $r$ elements $x$ of $A_1$ as $f(1)$. The sets $A_i \setminus \{x\}$ with $i \ge 2$ still satisfy Hall's condition and have at least $r - 1$ elements. By induction, or trivially if $r = 1$, one gets at least the stated number of systems. Now suppose that $|A(J)| = |J|$ for some nonempty proper subset $J$. Then $r \le |J| < n$, and by induction the family of the sets $A_i$ with $i \in J$ has at least $r!$ systems of distinct representatives. Each of them extends to the whole family, because the sets $A_i \setminus A(J)$ with $i \notin J$ satisfy Hall's condition. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Marshall Hall for the lower bound for the number of systems of distinct representatives, compare the statement with it and give the place.

## Depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md), for systems of distinct representatives

## Proof depends on

- [Distinct representatives of a family of finite sets](../hall-s-marriage-theorem/distinct-representatives-of-a-family-of-finite-s.md)

## Sources

- Marshall Hall, Jr., *Distinct representatives of subsets*, Bulletin of the American Mathematical Society 54 (1948), 922–926 (not read; unverified).
