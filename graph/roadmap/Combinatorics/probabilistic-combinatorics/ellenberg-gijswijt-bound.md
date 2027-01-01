# Ellenberg–Gijswijt bound for progression-free sets over the field of three elements

Let $n \ge 1$ be an integer, and let $A$ be a subset of $\mathbb{F}_3^n$ that does not contain three different elements $x, y, z$ with $x + y + z = 0$, that is, three different elements with $x + z = 2y$. Let $N$ be the number of the vectors $(e_1, \dots, e_n) \in \{0, 1, 2\}^n$ with $e_1 + \dots + e_n \le 2n/3$. Then

$$|A| \le 3N \le 3 \cdot 2.756^n .$$

## Expansion

If $x, y, z \in A$ satisfy $x + y + z = 0$, then two of them are equal, and then all three are equal, because $2x + z = 0$ means $z = x$ in $\mathbb{F}_3^n$. So the function $T(x, y, z) = \prod_{i=1}^{n} \bigl( 1 - (x_i + y_i + z_i)^2 \bigr)$ on $A^3$ with values in $\mathbb{F}_3$ is $1$ if $x = y = z$, and $0$ otherwise. By the theorem on diagonal tensors its slice rank is $|A|$. On the other hand, $T$ is a linear combination of products $x^\alpha y^\beta z^\gamma$ with exponents in $\{0, 1, 2\}$ and $|\alpha| + |\beta| + |\gamma| \le 2n$, where $|\alpha|$ is the sum of the exponents. In each of them one of the three sums is at most $2n/3$. Collecting the terms with the same $\alpha$, $\beta$ or $\gamma$, one sees that the slice rank is at most $3N$. Finally, for every real number $s$ with $0 < s \le 1$ one has $N \le \sum_e s^{|e| - 2n/3} = \bigl( (1 + s + s^2)\, s^{-2/3} \bigr)^n$, where $e$ runs through $\{0, 1, 2\}^n$. For $s = 0.6$ the base is less than $2.756$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Ellenberg and Gijswijt for the bound on subsets of $\mathbb{F}_q^n$ without three-term progressions, compare the case $q = 3$ with the statement, in particular the numerical constant, and give the place.

## Depends on

- [Field](../../Algebra/rings-and-fields/field.md), for $\mathbb{F}_3$
- [Progression-free sets](../additive-combinatorics/progressions-dense-sets/arithmetic-progressions-and-progression-free-set/is-apof-length-free.md), for the condition on $A$, with three terms
- [Set arithmetic progressions with given first term and difference](../additive-combinatorics/progressions-dense-sets/arithmetic-progressions-and-progression-free-set/is-apof-length-with.md), for the three distinct terms

## Proof depends on

- [Slice rank of a diagonal tensor over a field](slice-rank-of-diagonal-tensors.md), for the slice rank of $T$

## Related topics

- [Largest cap set in dimension three](../additive-combinatorics/progressions-dense-sets/roth-numbers-and-three-term-progressions/small-values-of-cap-set-sizes-and-roth-numbers/cap-set-dim-three.md)
- [Croot–Lev–Pach lemma for polynomials over a finite field](croot-lev-pach-lemma.md)

## Sources

- J. S. Ellenberg and D. Gijswijt, *On large subsets of $\mathbb{F}_q^n$ with no three-term arithmetic progression*, Annals of Mathematics 185 (2017), 339–343 (not read; unverified).
