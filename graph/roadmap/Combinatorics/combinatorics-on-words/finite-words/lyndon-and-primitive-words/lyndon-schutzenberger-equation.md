# The Lyndon–Schützenberger equation in a free monoid

Let $A$ be a set, and let $x, y, z$ be finite words over $A$, possibly empty. For a natural number $k$ let $x^k$ be the concatenation of $k$ copies of $x$. Suppose that

$$x^m y^n = z^p$$

for some integers $m, n, p \ge 2$. Then there are a word $t$ over $A$ and natural numbers $i, j, k$ with $x = t^i$, $y = t^j$ and $z = t^k$.

## Expansion

If all three words are empty, let $t$ be empty. If exactly one of them is empty, it is $x$ or $y$, and the claim follows from the uniqueness of primitive roots. Otherwise take a counterexample in which $z$ is as short as possible. One can replace the three words by their primitive roots, so let them be primitive; the exponents stay at least $2$. The words $x^m$ and $z^p$ begin alike. If $x^m$ had length at least $|x| + |z|$, the periodicity lemma of Fine and Wilf would make $x$ and $z$ powers of one word, and then $y$ as well. So $(m - 1)|x| < |z|$, and in the same way, from the end of the words, $(n - 1)|y| < |z|$.

Let $p \ge 3$. As $z$ is longer than $x$, it has at least two letters. Order the finitely many letters that occur in it, and let $z'$ be the least rotation of $z$. Since $z$ is primitive, $z'$ has no border, that is, no nonempty proper prefix of $z'$ is also a suffix of it. It occurs in $z^p$ at two places, one directly after the other, so it occurs inside $x^m$ or inside $y^n$. Then $z'$ has the period $|x|$ or $|y|$, which is less than $|z'|$, and so it has a border, a contradiction.

Let $p = 2$. Reading all words backwards if necessary, let $x^m$ be at least as long as $z$. It is longer, since $z$ is primitive. So $x^m = zu$ and $z = u y^n$ with a nonempty word $u$, which is shorter than $x$, and $x^m = u y^n u$. The word $u$ is a prefix and a suffix of $x$. Write $x = x_1 u$ and $w = u x_1$. Then $u^2 y^n = w^m$, and $w$ is shorter than $z$. By the choice of the counterexample $u$, $y$ and $w$ are powers of one word. Then so are $z = u y^n$ and $x^m = zu$, and also $x$, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Lyndon and Schützenberger for the equation, which they treat in a free group, and in the article of Harju and Nowotka for the case of words, compare the statement with them and give the places.

## Depends on

None.

## Proof depends on

- [Unique primitive root of a word](../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/unique-primitive-root.md)
- [Periodicity lemma of Fine and Wilf](../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)
- [Primitive word](is-primitive-word.md)
- [Border of a word](is-word-border.md)
- [Two unbordered rotations](two-unbordered-rotations.md)

## Related topics

- [The conjugacy equation in a free monoid](append-eq-append-iff-conjugate.md)
- [Commuting words are powers of a common word](../../../../TheoryOfComputation/decision-procedures/word-equations-with-length/commuting-words-are-powers-of-a-common-word.md)

## Sources

- R. C. Lyndon and M.-P. Schützenberger, "The equation $a^M = b^N c^P$ in a free group", *Michigan Mathematical Journal* 9 (1962), 289–298 (not read; unverified).
- T. Harju and D. Nowotka, "The equation $x^i = y^j z^k$ in a free semigroup", *Semigroup Forum* 68 (2004), 488–490 (not read; unverified).
