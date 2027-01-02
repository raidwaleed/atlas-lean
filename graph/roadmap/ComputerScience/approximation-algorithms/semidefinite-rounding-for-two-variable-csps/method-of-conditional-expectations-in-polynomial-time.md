# Method of conditional expectations in polynomial time

Consider instances, given as strings, that describe an integer $n \ge 0$, for each $i \in \{1, \dots, n\}$ a finite set $A_i$ with a probability measure $\mu_i$ on it, and a function $f : \Omega \to \mathbb{R}$ on $\Omega = \prod_{i=1}^{n} A_i$. The instance contains, for each $i$, a list of elements of $A_i$ in which every element of $A_i$ occurs. The measures and the function may be described in any form. For $x \in \Omega$ let $E_0(x), \dots, E_n(x)$ be the prefix expectations of [the method of conditional expectations](method-of-conditional-expectations.md).

Suppose that the numbers $E_i$ can be computed and compared exactly in polynomial time, in the following sense: given an instance, an index $i \in \{1, \dots, n\}$ and two points $x, y \in \Omega$, written with entries of the lists, one can decide in time polynomial in the length of the instance whether $E_i(x) \lt E_i(y)$. Then the point $x$ that the method finds with these lists can be computed in time polynomial in the length of the instance. In particular, a point $x \in \Omega$ with $f(x) \ge \mathbb{E}_\mu[f]$, where $\mu = \bigotimes_i \mu_i$, can be computed in polynomial time.

The statement is derived here.

## Depends on

- [The method of conditional expectations on finite product spaces](method-of-conditional-expectations.md)

## Proof depends on

- [The method of conditional expectations on finite product spaces](method-of-conditional-expectations.md)

## Proof sketch

For $n = 0$ the set $\Omega$ has one point. Let $n \ge 1$. Each $A_i$ carries a probability measure, so its list has at least one entry. Start from the first entries of the lists. At step $i$, go through the list of $A_i$ and keep the first entry for which $E_i$ is largest among the entries seen so far; this takes one comparison of $E_i$ at two points for each entry after the first. The number of comparisons in all steps is less than the number of entries of all lists, and each takes polynomial time. The steps are those of the method, so the result is its point $x$, and $f(x) \ge \mathbb{E}_\mu[f]$.

## Expansion

- Find a source that states the running time of the method under these two conditions, and compare it with the statement.

## Sources

- derived here, from the method on the linked page.
