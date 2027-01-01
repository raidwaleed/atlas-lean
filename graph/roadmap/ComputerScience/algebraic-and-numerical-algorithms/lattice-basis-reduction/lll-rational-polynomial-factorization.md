# Lenstra–Lenstra–Lovász theorem: deterministic polynomial-time factorization of rational polynomials

Every nonzero univariate polynomial with rational coefficients can be factored completely into a constant and irreducible factors in deterministic polynomial time (for integer coefficients, into its content and primitive irreducible factors; the content, an integer, is not factored) by reducing factor recombination to short-vector approximation via LLL lattice basis reduction.

**Theorem (Lenstra, Lenstra, and Lovász, 1982).** Let $f \in \mathbb{Z}[x]$ be a primitive polynomial of degree $d \ge 1$ with Euclidean coefficient norm $\|f\|_2$. Then the complete factorization of $f$ into irreducible polynomials in $\mathbb{Z}[x]$ (equivalently, in $\mathbb{Q}[x]$ by Gauss's lemma) can be computed deterministically in time

$$
O\!\left(d^{12} + d^9 (\log \|f\|_2)^3\right)
$$

bit operations (in particular, deterministic time polynomial in $d$ and the bit length of the coefficients of $f$).

## Depends on

None.

## Proof depends on

- [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md)
- [Berlekamp's theorem: deterministic polynomial-time factorization over finite fields of small characteristic](../../../FieldTheory/finite-fields/factoring-polynomials-over-finite-fields/berlekamp-polynomial-factorization.md)

## Expansion

Formalize the LLL polynomial-factorization reduction: (1) reduce $f$ to a primitive square-free polynomial in $\mathbb{Z}[x]$ via $\gcd(f, f')$; (2) for the current primitive square-free $f$, which is irreducible if its degree is $1$, find the smallest prime $p \nmid \mathrm{lc}(f)\,\mathrm{disc}(f)$, where $\mathrm{lc}(f)$ is the leading coefficient, so that reduction modulo $p$ keeps the degree and square-freeness ($2x + 1$ and $(2x + 1)(x + 1)$ have discriminant $1$, but lose degree modulo $2$; $p$ is bounded by $O(d \log(d \|f\|_2))$ via Chebyshev's prime bound) and compute the irreducible factorization of $f \bmod p$ deterministically via Berlekamp's algorithm ([Berlekamp's theorem: deterministic polynomial-time factorization over finite fields of small characteristic](../../../FieldTheory/finite-fields/factoring-polynomials-over-finite-fields/berlekamp-polynomial-factorization.md)); (3) Hensel-lift one irreducible factor $h \bmod p$ to a factor $h_k \bmod p^k$ for $p^k > 2^{2d^2} \|f\|_2^{2d}$; and (4) construct the integer lattice $L(h_k, m)$ of polynomials of degree $\le m$ divisible by $h_k$ modulo $p^k$, apply [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md) to obtain a short vector $b_1 \in L$ that must share a nontrivial $\gcd$ with $f$ in $\mathbb{Z}[x]$ whenever the true irreducible factor $h_0 \mid f$ divisible by $h_k \bmod p^k$ has degree $\le m$ (via Landau–Mignotte coefficient bounds and resultant non-vanishing), and iterate over $m$ to extract every irreducible factor.

When $m \le d$ and the algorithm in (4) uses the parameter $\delta = 3/4$, the smaller lift $p^k > 2^{d^2}\|f\|_2^{2d}$ in (3) already suffices. In place of the Landau–Mignotte bound, use that every factor $h_0$ of $f$ in $\mathbb{Z}[x]$ satisfies $\|h_0\|_2 < 2^{d/2}\|f\|_2$, which follows from Jensen's formula, the inequality of arithmetic and geometric means, and Parseval's identity. If $\deg h_0 \le m$, then $h_0$ lies in $L(h_k, m)$, so $\|b_1\|_2 \le 2^{m/2}\|h_0\|_2 < 2^d\|f\|_2$. With $h_k$ taken monic, it has positive degree and divides both $f$ and $b_1$ modulo $p^k$, so $p^k$ divides the resultant $\operatorname{Res}(f, b_1)$, while Hadamard's inequality bounds its absolute value by $\|f\|_2^{\deg b_1}\|b_1\|_2^d < 2^{d^2}\|f\|_2^{2d} < p^k$. So the resultant vanishes, and $b_1$ has a common factor with $f$.

## Sources

- A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, "Factoring polynomials with rational coefficients", *Mathematische Annalen* 261(4) (1982), 515–534.
