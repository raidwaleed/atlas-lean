# The p-adic norm and the field of p-adic numbers

Fix a prime $p$. An element of $\mathbb Q_p$ is represented by a Cauchy sequence $(a_n)$ of rational numbers for the $p$-adic absolute value. For a nonzero rational $a$, this absolute value is $p^{-v_p(a)}$, where $v_p(a)$ counts the powers of $p$ in its numerator minus those in its denominator; at zero it is zero. The rational-valued absolute value on $\mathbb Q_p$ assigns zero to the class of a sequence tending to zero and otherwise takes the eventually constant value of $|a_n|_p$.

## Idea

In the $5$-adic metric the sequence $1+5^n$ approaches one. Its terms need not stabilise, but for $n\ge1$ their absolute values are all one. It is this size, rather than any eventual rational value of the terms, that descends to the completion.

## Statements

- [The rational-valued absolute value on the completed field](the-rational-valued-absolute-value-on-the-comple.md) — `padicNormE`.

## In Mathlib

- [`padicNorm`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Padics/PadicNorm.lean#L45 "padicNorm") — defines the rational-valued size of a rational input, assigning zero to zero.
- [`Padic.eq_padicNorm`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Padics/PadicNumbers.lean#L861 "Padic.eq_padicNorm") — the norm after embedding a rational in the completion agrees with its original size.
- [`Padic.valuation_p_lt_one`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/NumberTheory/Padics/ValuativeRel.lean#L47 "Padic.valuation_p_lt_one") — any multiplicative valuation inducing the standard valuative relation on the completed field takes the prime to a value below one.
