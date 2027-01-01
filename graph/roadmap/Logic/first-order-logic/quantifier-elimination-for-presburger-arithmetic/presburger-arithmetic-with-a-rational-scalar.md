# Presburger arithmetic with a rational scalar

For rational $\alpha$, deciding [$\alpha$-PA sentences](../../model-theory/undecidable-theories/expansions-of-presburger-arithmetic/presburger-arithmetic-with-scalar-multiplication.md) is equivalent to deciding Presburger arithmetic, the first-order [theory](../theory-of-structure.md) of $(\mathbb Z, <, +)$.

Let $\alpha$ be a rational number. The coefficients and constant terms of an $\alpha$-PA sentence lie in $\mathbb Z[\alpha] \subseteq \mathbb Q$ and are given as fractions of integers in binary. First-order sentences are in the language with the relation symbol $<$, the function symbol $+$ and equality.

**Theorem.** Let $\alpha \in \mathbb Q$.

1. There is an algorithm that turns every $\alpha$-PA sentence into a first-order sentence that is true in $(\mathbb Z, <, +)$ if and only if the $\alpha$-PA sentence is true.
2. There is an algorithm that turns every first-order sentence into an $\alpha$-PA sentence that is true if and only if the first-order sentence is true in $(\mathbb Z, <, +)$.
3. There is an algorithm that decides whether an $\alpha$-PA sentence is true.

## Depends on

- [Presburger arithmetic with scalar multiplications](../../model-theory/undecidable-theories/expansions-of-presburger-arithmetic/presburger-arithmetic-with-scalar-multiplication.md): the $\alpha$-PA sentences and their truth.
- [Complete theory of a first-order structure](../theory-of-structure.md): the theory of $(\mathbb Z, <, +)$.

## Proof depends on

- [Quantifier elimination for Presburger arithmetic](quantifier-elimination-for-presburger-arithmetic.md): part 3, from part 1.
- [Prenex transformation preserves equivalence](../automated-deduction/prenex-transformation-preserves-equivalence.md): part 2.

## Expansion

Compare the statement with the source, which has the definition of $\alpha$-PA sentences for real $\alpha$. Check the proof in the change description, in particular its treatment of the constant terms: the language of $(\mathbb Z, <, +)$ has no symbol for the number $1$.

## Sources

- P. Hieronymi, D. Nguyen and I. Pak, "Presburger Arithmetic with algebraic scalar multiplications", *Logical Methods in Computer Science* 17(3), 2021, article 4, pp. 4:1–4:34, <https://doi.org/10.46298/lmcs-17(3:4)2021>, Section 1.1, for the definition (1.1) of $\alpha$-PA sentences. The equivalence and the decidability for rational $\alpha$ are derived here.
