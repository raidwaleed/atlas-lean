# The Golomb–Gordon–Welch bound for comma-free codes

Let $A$ be an alphabet with $q \ge 1$ letters, let $n \ge 1$, and let $D$ be a set of words of length $n$ over $A$. The set $D$ is a *comma-free code* if for all $u, v \in D$, equal or different, no word of $D$ occurs in the word $a_1 a_2 \cdots a_{2n} = u v$ at an inner place: for $1 \le i \le n - 1$ the word $a_{i+1} a_{i+2} \cdots a_{i+n}$ does not belong to $D$.

If $D$ is a comma-free code, then

$$
|D| \le \frac1n \sum_{d \mid n} \mu(d)\, q^{n/d},
$$

where the sum runs over the positive divisors $d$ of $n$ and $\mu$ is the Möbius function.

## Expansion

Let $D$ be a comma-free code. If a word $u \in D$ were a power $v^k$ with $k \ge 2$, then $u$ would occur in $u u$ at an inner place. So every word in $D$ is primitive. A rotation of $u$ that is different from $u$ occurs in $u u$ at an inner place, so it does not belong to $D$. The $n$ rotations of a primitive word of length $n$ are different from each other and are primitive too. So the primitive words of length $n$ are divided into classes of $n$ words each, and $D$ contains at most one word of each class. Hence $n |D|$ is at most the number $P(n)$ of primitive words of length $n$. Every word of length $n$ is a power of exactly one primitive word, whose length divides $n$, so $q^n = \sum_{d \mid n} P(d)$, and the Möbius inversion formula gives $P(n) = \sum_{d \mid n} \mu(d) q^{n/d}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Golomb, Gordon and Welch for the upper bound for the size of a comma-free dictionary, compare the definition and the statement with it and give the place.

## Depends on

- [Möbius function](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

- [Primitive word](../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word.md)
- [Primitivity via distinct rotations](../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-iff-nodup-cyclic-permu.md)
- [Unique primitive root of a word](../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Möbius inversion formula for divisor sums](../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)

## Related topics

- [Witt's formula for the number of Lyndon words of given content](../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/card-lyndon-words-of-content-eq-witt-mul.md)

## Sources

- S. W. Golomb, B. Gordon and L. R. Welch, "Comma-free codes", *Canadian Journal of Mathematics* 10 (1958), 202–209 (not read; unverified).
