# Prime implicants and sums of products with the fewest literals

Let $n \ge 0$ and let $f \colon \{0, 1\}^n \to \{0, 1\}$ be a Boolean function of the variables $x_1, \dots, x_n$. A *literal* is one of the variables $x_i$ or one of the negations $\bar{x}_i$. A *term* is a set of literals that contains at most one of $x_i$ and $\bar{x}_i$ for each $i$; it has the value $1$ at a point if all its literals have the value $1$ there, and otherwise the value $0$. So the empty term has the value $1$ everywhere. A term $T$ is an *implicant* of $f$ if $f$ has the value $1$ at every point at which $T$ has the value $1$. It is a *prime implicant* if, in addition, no proper subset of $T$ is an implicant of $f$.

A *sum of products* for $f$ is a finite set of terms such that, at every point, $f$ has the value $1$ if and only if at least one of these terms has the value $1$. Its *number of literals* is the sum of the numbers of elements of its terms.

There is a sum of products for $f$ with the least possible number of literals, and every term in every such sum of products is a prime implicant of $f$.

## Expansion

The function $f$ has a sum of products, for instance the set of all terms with $n$ literals that are implicants of $f$. So there is one with the least number of literals. Each term of a sum of products for $f$ is an implicant of $f$. Suppose that a term $T$ in a sum of products for $f$ is not a prime implicant. Then some proper subset $T'$ of $T$ is an implicant of $f$. Replace $T$ by $T'$. At every point at which $T$ has the value $1$ the term $T'$ has the value $1$ too, and $T'$ has the value $1$ only where $f$ has the value $1$. So the new set is again a sum of products for $f$, and it has fewer literals. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Quine for the theorem that the simplest normal formulas consist of prime implicants, compare the measure of simplicity and the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [The Quine–McCluskey procedure for prime implicants](quine-mccluskey-procedure.md)
- [Minimal true inputs give a smallest DNF for a monotone Boolean property](../lower-bounds-for-restricted-circuits/minimal-accepting-dnf.md)

## Sources

- W. V. Quine, "The problem of simplifying truth functions", *The American Mathematical Monthly* 59 (1952), 521–531 (not read; unverified).
