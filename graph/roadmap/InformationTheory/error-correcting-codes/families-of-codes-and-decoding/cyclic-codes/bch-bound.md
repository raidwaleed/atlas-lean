# The BCH bound for cyclic codes

Let $\mathbb{F}_q$ be a finite field, and let $n \ge 1$ be an integer that is coprime to $q$. Let $\alpha$ be an element of order $n$ in the multiplicative group of an extension field of $\mathbb{F}_q$; such an element exists because $n$ and $q$ are coprime. Let $C \subseteq \mathbb{F}_q^n$ be a [cyclic code](generator-and-check-polynomials.md), and write a word $(c_0, \dots, c_{n-1})$ as the polynomial $c(x) = c_0 + c_1 x + \dots + c_{n-1} x^{n-1}$.

Let $b$ and $\delta \ge 2$ be integers such that

$$c(\alpha^{b+i}) = 0 \qquad \text{for every } c \in C \text{ and } 0 \le i \le \delta - 2.$$

Then every word in $C$ other than $0$ has at least $\delta$ coordinates that are not $0$. So, if $C \ne \{0\}$, the [minimum distance](../../linear-codes/min-dist.md) of $C$ is at least $\delta$.

## Expansion

Let $c \in C$ have $w$ coordinates that are not $0$, at the places $j_1, \dots, j_w$, with $1 \le w \le \delta - 1$, and put $X_i = \alpha^{j_i}$. The elements $X_1, \dots, X_w$ are different, as $\alpha$ has order $n$. The first $w$ conditions say that $\sum_{i=1}^w c_{j_i} X_i^{b} X_i^{e} = 0$ for $e = 0, \dots, w - 1$. So $\sum_{i=1}^w c_{j_i} X_i^b f(X_i) = 0$ for every polynomial $f$ of degree at most $w - 1$ over the extension field that contains $\alpha$. Take for $f$ the product of the factors $x - X_i$ with $i \ne 1$: only the term for $i = 1$ is left, and it is not $0$. This is a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Hocquenghem and of Bose and Ray-Chaudhuri and in the book of MacWilliams and Sloane for the bound on the minimum distance, compare the statement with them, in particular the first exponent and the field, and give the places.

## Depends on

- [Generator and check polynomials of cyclic codes](generator-and-check-polynomials.md)
- [Minimum distance](../../linear-codes/min-dist.md)

## Proof depends on

- [Minimum distance equals minimum weight](../../linear-codes/min-dist-eq-min-weight.md)

## Related topics

- [The Hartmann–Tzeng bound for cyclic codes](hartmann-tzeng-bound.md)

## Sources

- A. Hocquenghem, "Codes correcteurs d'erreurs", *Chiffres* 2 (1959), 147–156 (not read; unverified).
- R. C. Bose and D. K. Ray-Chaudhuri, "On a class of error correcting binary group codes", *Information and Control* 3 (1960), 68–79 (not read; unverified).
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977 (not read; unverified).
