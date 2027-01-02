# The existential theory of a quadratic extension reduces to that of the base field

Let $E$ be a [field](../../../../Algebra/rings-and-fields/field.md) and $n$ an integer such that $n\cdot1$ is not a square in $E$, and let $M=E(\sqrt n)$, the field $E[t]/(t^2-n)$. An existential sentence of the language of rings $\{+,-,\cdot,0,1\}$ is a sentence $\exists\bar x\,\psi$ with $\psi$ quantifier-free and without parameters.

**Theorem.** There is a computable map $\sigma\mapsto\sigma^*$ on existential ring sentences, depending only on $n$, such that for every such $\sigma$

$$
M\models\sigma\iff E\models\sigma^*.
$$

Consequently, if the existential theory of $M$ is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), then neither is the existential theory of $E$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The statement and its proof are derived here. A good expansion compares it with the coordinate interpretation in the proof of Theorem 5.1 of the source below, with an exact locator.

## Sources

The statement and its proof are derived here; the proof is in the commit message.

- Philip Dittmann, "Two examples concerning existential undecidability in fields", *The Journal of Symbolic Logic* 90(2):552–563, 2025, doi:10.1017/jsl.2023.87, proof of Theorem 5.1, for the use of this interpretation (not read; unverified).
