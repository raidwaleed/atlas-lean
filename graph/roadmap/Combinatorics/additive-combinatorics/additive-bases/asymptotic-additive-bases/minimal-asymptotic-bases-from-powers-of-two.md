# Minimal asymptotic bases of every order $h \ge 2$ from powers of two

Let $h \ge 2$ be an integer. A set $A$ of nonnegative integers is an *asymptotic basis of order $h$* if all but finitely many nonnegative integers are sums of exactly $h$ elements of $A$, repetitions allowed. It is *minimal* if, moreover, for every $a \in A$ infinitely many nonnegative integers are not sums of exactly $h$ elements of $A \setminus \{a\}$.

Let $L$ be a positive integer with $2^L \ge h + 1$. For each integer $i$ with $0 \le i < h$ let $W_i$ be the set of all integers $j \ge 0$ with $\lfloor j/L \rfloor \equiv i \pmod h$, and let $A_i$ be the set of all sums $\sum_{j \in T} 2^j$ over the nonempty finite subsets $T$ of $W_i$. Then $A = A_0 \cup \dots \cup A_{h-1}$ is a minimal asymptotic basis of order $h$.

## Expansion

Each $n \ge h$ is a sum of $h$ elements of $A$. If $n$ has at least $h$ binary digits $1$, sort the powers of two in its binary expansion by the sets $W_i$ and split the resulting parts further until there are $h$ of them. Otherwise split powers $2^j$ with $j \ge 1$ into two halves, one at a time, until there are $h$ powers of two.

For minimality let $a \in A_i$, and let $c$ be a multiple of $hL$ with $2^c > a$. Let $n = a + \sum_{0 \le j < c, \ j \notin W_i} 2^j$. Suppose that $n$ is a sum of $h$ elements of $A$. For $k \ne i$ the set $W_k$ contains $L$ consecutive exponents $M, \dots, M + L - 1$ below $c$, at all of which $n$ has the digit $1$. Elements of $A$ outside $A_k$ have the digit $0$ there, and $h$ such elements, reduced modulo $2^{M+L}$, have a sum smaller than $h\, 2^M \le 2^{M+L} - 2^M$, while $n$ reduced modulo $2^{M+L}$ is at least $2^{M+L} - 2^M$; so at least one summand is in $A_k$. Hence there is a summand from $A_k$ for every $k \ne i$, and one summand $y$ remains. Now add the digits from the lowest on. No carry occurs: at an exponent in $W_k$ with $k \ne i$ at most two summands have the digit $1$, and below $c$ their number is odd because $n$ has the digit $1$; at an exponent in $W_i$ only $y$ can have the digit $1$. All summands are smaller than $2^c$, because $n$ is. So $y$ has the digits of $a$ at the exponents in $W_i$. As $a \ne 0$, it follows that $y \in A_i$ and $y = a$. So $n$ is not a sum of $h$ elements of $A \setminus \{a\}$, and there are infinitely many such $n$, one for each $c$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Nathanson's articles for minimal asymptotic bases built from powers of two, compare the statement and its condition on $L$ with them and give the place.

## Depends on

- [Asymptotic additive basis of order $n$](is-asymptotic-add-basis-of-order.md), for asymptotic bases

## Proof depends on

- [Digits from repeated division](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/digits-from-repeated-division.md), in base two
- [Recovering a digit list from its value](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/recovering-a-digit-list-from-its-value.md), for the uniqueness of the binary digits, omitting leading zeros

## Related topics

- [Minimal additive basis of order 2](is-minimal-additive-basis-order2.md): the definition for $h = 2$

## Sources

- M. B. Nathanson, *Minimal bases and maximal nonbases in additive number theory*, Journal of Number Theory 6 (1974), 324–333 (not read; unverified).
- M. B. Nathanson, *Minimal bases and powers of 2*, Acta Arithmetica 49 (1988), 525–532 (not read; unverified).
