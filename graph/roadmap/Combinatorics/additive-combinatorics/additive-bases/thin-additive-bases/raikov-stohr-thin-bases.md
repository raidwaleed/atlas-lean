# Thin additive bases of Raikov and Stöhr

For every integer $h \ge 1$ there is a set $A$ of nonnegative integers such that every nonnegative integer is a sum of exactly $h$ elements of $A$, repetitions allowed, and such that for every real $x \ge 1$ the number $A(x)$ of positive elements of $A$ that are at most $x$ satisfies

$$x^{1/h} - 1 < A(x) \le 2h\, x^{1/h}.$$

## Expansion

For each integer $i$ with $0 \le i < h$ let $A_i$ be the set of all sums of finitely many distinct powers $2^j$ with integers $j \ge 0$ and $j \equiv i \pmod h$; the empty sum $0$ is in each $A_i$. Let $A$ be the union of the sets $A_i$. The binary expansion of a nonnegative integer, sorted by the residues of the exponents modulo $h$, writes it as a sum of one element from each $A_i$. If $2^m \le x < 2^{m+1}$, an element of $A_i$ that is at most $x$ uses only exponents $j \le m$, of which at most $(m + h)/h$ are congruent to $i$. So $A_i$ has at most $2^{(m+h)/h} \le 2 x^{1/h}$ elements that are at most $x$. For the lower bound, each of the $\lfloor x \rfloor + 1$ integers from $0$ to $x$ is a sum of $h$ elements of $A$ that are at most $x$, and there are at most $(A(x) + 1)^h$ such sums. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Raikov and of Stöhr for a basis of order $h$ whose counting function is at most a constant times $x^{1/h}$, compare the statement with it and give the place.

## Depends on

- [Exact additive basis of order $n$](../asymptotic-additive-bases/is-add-basis-of-order.md), for the first property of $A$

## Proof depends on

- [Digits from repeated division](../../../../NumberTheory/digits-numeration/digit-properties/base-expansions-of-natural-numbers/digits-from-repeated-division.md), in base two

## Sources

- D. Raikov, *Über die Basen der natürlichen Zahlenreihe*, Matematicheskii Sbornik 2 (1937), 595–597 (not read; unverified).
- A. Stöhr, *Eine Basis h-ter Ordnung für die Menge aller natürlichen Zahlen*, Mathematische Zeitschrift 42 (1937), 739–743 (not read; unverified).
