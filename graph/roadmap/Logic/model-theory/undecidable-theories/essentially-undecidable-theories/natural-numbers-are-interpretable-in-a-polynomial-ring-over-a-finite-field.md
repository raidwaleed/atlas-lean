# The natural numbers are interpretable in a polynomial ring over a finite field

Let $p$ be a prime, and regard the polynomial ring $\mathbb F_p[t]$ as a structure for the language of rings with a constant symbol for $t$.

**Theorem.** The set $\{t^n : n \in \mathbb N\}$ and the relations

$$\{(t^a, t^b, t^{a+b}) : a, b \in \mathbb N\}, \qquad \{(t^a, t^b, t^{ab}) : a, b \in \mathbb N\}$$

are definable in $\mathbb F_p[t]$ by formulas of this language without parameters. So the structure $(\mathbb N, +, \cdot)$ is
[interpretable without parameters](interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md) in $\mathbb F_p[t]$, by the map $t^n \mapsto n$.

For an interpretation in the language of rings alone, see clause 2 of
[Polynomial rings over indecomposable rings have undecidable theories](../../../../Algebra/polynomials/theories-of-polynomial-rings/indecomposable-polynomial-rings-are-undecidable.md).

## Expansion

- Formalize the statement, derived here.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Interpreting a model of a finitely axiomatized essentially undecidable theory gives hereditary undecidability](interpreting-an-essentially-undecidable-model-gives-hereditary-undecidability.md), for the definition of interpretability without parameters

## Proof depends on

- [The greatest common divisor of $X^a-1$ and $X^b-1$](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/gcd-of-x-pow-a-minus-one-and-x-pow-b-minus-one.md): for $a,b\ge1$, $t^a-1$ divides $t^b-1$ exactly when $a$ divides $b$; the cases $a=0$ or $b=0$ are checked directly, as $t^0-1=0$, $0$ divides only $0$, and $t^n-1\ne0$ for $n\ge1$ (plain text). So ring divisibility of $y-1$ by $x-1$ interprets divisibility on the exponents.
- [Multiplication is definable from addition and divisibility](../expansions-of-presburger-arithmetic/natural-numbers-with-addition-and-divisibility.md): a formula in $+$ and divisibility, without parameters, defining multiplication on $\mathbb N$, translated to the powers of $t$ with the ring product for addition and the divisibility of $y-1$ by $x-1$ for divisibility.
- [The factor theorem for a linear polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/factor-theorem.md): $t-1$ divides $f$ exactly when $f(1)=0$, so $t-1$ divides $ct^n-1$ only for $c=1$.
- The units of $\mathbb F_p[t]$ are the nonzero constants, and $t$ is prime, so the divisors of $t^n$ are the associates of the $t^k$ with $k\le n$ (Mathlib, `Polynomial.isUnit_iff`, `Polynomial.prime_X`, `dvd_prime_pow`).
- Descent for the converse, by induction on the degree, for nonzero polynomials $x$ satisfying the divisor condition alone (every non-unit divisor is divisible by $t$): a non-unit $x$ has an irreducible factor, which is a non-unit divisor, hence divisible by $t$ and an associate of $t$, so $x=t\,x'$; every divisor of $x'$ divides $x$, so $x'$ again satisfies the divisor condition, and $x'$ has degree one less (Mathlib, `WfDvdMonoid.exists_irreducible_factor`, `dvd_trans`, `Polynomial.natDegree_X_mul`). So $x=c\,t^n$ with $c$ a unit, and evaluation at $1$ then normalizes $c$: $t-1$ divides $ct^n-1$ only if $c\cdot1^n-1=0$ (Mathlib, `Polynomial.eval_sub`, `Polynomial.eval_pow`, `Polynomial.eval_X`, `Polynomial.eval_C`).
- The powers $t^n$ are pairwise distinct, as $t^n$ has degree $n$, and $t^at^b=t^{a+b}$; for $n\ge1$, $t^n-1$ has degree $n$, so it is nonzero, which settles the zero-exponent cases (Mathlib, `Polynomial.natDegree_X_pow`, `Polynomial.natDegree_X_pow_sub_C`, `pow_add`).
- The interpretation: its domain is the set defined by $\mathrm{Pow}$, interpreted equality is ordinary equality of polynomials, and the arithmetic zero is represented by $1=t^0$, not by the zero polynomial, and one by $t$. A formula of $(\mathbb N,+,\mid)$ is translated by restricting every quantifier to $\mathrm{Pow}$ ($\exists u$ becomes $\exists u\,(\mathrm{Pow}(u)\wedge\dots)$ and $\forall u$ becomes $\forall u\,(\mathrm{Pow}(u)\to\dots)$), replacing $x+y=z$ by $xy=z$ and $x\mid y$ by "$x-1$ divides $y-1$"; by induction on formulas, the translation holds at $t^{a_1},\dots,t^{a_k}$ exactly when the formula holds at $a_1,\dots,a_k$ (plain text).

## Sources

The theorem is derived here. The references concern the interpretability of the natural numbers in $\mathbb F_p[t]$ with a constant for $t$.

- B. Tyrrell, "Finite undecidability in NIP fields", *The Journal of Symbolic Logic* 90(2):509–532, 2025, doi:10.1017/jsl.2023.73, arXiv:2210.12729v4, proof of Corollary 1.8, where it is used without proof (not read; unverified).
- R. M. Robinson, "Undecidable rings", *Transactions of the American Mathematical Society* 70 (1951), 137–159, §4a–4b (not read; unverified).
