# The Quine–McCluskey procedure for prime implicants

Let $n \ge 0$ and let $f \colon \{0, 1\}^n \to \{0, 1\}$ be a Boolean function of the variables $x_1, \dots, x_n$. Terms, implicants and [prime implicants](prime-implicants-and-minimal-sums.md) of $f$ are understood as on the linked page: a term is a set of literals $x_i$ and $\bar{x}_i$ that does not contain both $x_i$ and $\bar{x}_i$ for any $i$, an implicant is a term that has the value $1$ only where $f$ has the value $1$, and a prime implicant is an implicant of which no proper subset is an implicant.

Define sets $L_n, L_{n-1}, \dots, L_0$ of terms as follows. The set $L_n$ consists of the terms with $n$ literals that are implicants of $f$; there is one for each point at which $f$ has the value $1$. For $0 \le k < n$ the set $L_k$ consists of all terms $T$ with $k$ literals for which there is an index $i$ such that $T$ contains neither $x_i$ nor $\bar{x}_i$ and both $T \cup \{x_i\}$ and $T \cup \{\bar{x}_i\}$ belong to $L_{k+1}$. For every such $T$ and $i$ call these two terms of $L_{k+1}$ *combined*.

Then $L_k$ is the set of all implicants of $f$ with $k$ literals, for $0 \le k \le n$, and the prime implicants of $f$ are exactly the terms in $L_0 \cup L_1 \cup \dots \cup L_n$ that are never combined.

## Expansion

A term $T$ without $x_i$ and $\bar{x}_i$ has the value $1$ at a point if and only if one of the terms $T \cup \{x_i\}$ and $T \cup \{\bar{x}_i\}$ has the value $1$ there. So $T$ is an implicant of $f$ if and only if both of these terms are implicants. By induction from $k = n$ downwards, $L_k$ consists of all implicants with $k$ literals, since for $k < n$ every term with $k$ literals leaves out some variable. If a term $U$ in $L_{k+1}$ is combined, then a proper subset of $U$ is an implicant, so $U$ is not prime. Conversely, let $U$ be an implicant that is not prime. Then a proper subset of $U$ is an implicant. Adding literals of $U$ to it, if necessary, one gets an implicant $T$ that has exactly one literal less than $U$, and $U$ is combined with another term to give $T$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of McCluskey for the method that finds all prime implicants, compare the description of the procedure with it and give the place.

## Depends on

- [Prime implicants and sums of products with the fewest literals](prime-implicants-and-minimal-sums.md), for the definitions

## Proof depends on

None.

## Sources

- W. V. Quine, "The problem of simplifying truth functions", *The American Mathematical Monthly* 59 (1952), 521–531 (not read; unverified).
- E. J. McCluskey, "Minimization of Boolean functions", *The Bell System Technical Journal* 35 (1956), 1417–1444 (not read; unverified).
