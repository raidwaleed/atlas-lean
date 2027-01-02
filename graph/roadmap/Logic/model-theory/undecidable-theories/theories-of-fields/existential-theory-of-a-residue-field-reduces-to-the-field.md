# The existential theory of a residue field reduces to that of the field

Let $M$ be a [field](../../../../Algebra/rings-and-fields/field.md) and let $\mathcal O\subseteq M$ be a subring that is a local ring, with maximal ideal $\mathfrak m$, so that the elements of $\mathcal O$ outside $\mathfrak m$ are exactly its units. Write $\bar M=\mathcal O/\mathfrak m$ for the residue field. Suppose that there are existential formulas $\rho(x)$ and $\mu(x)$ of the language of rings $\{+,-,\cdot,0,1\}$, without parameters, such that $\mathcal O=\{x\in M:M\models\rho(x)\}$ and $\mathfrak m=\{x\in M:M\models\mu(x)\}$.

**Theorem.** There is a computable map $\sigma\mapsto\sigma'$ on existential ring sentences, depending only on $\rho$ and $\mu$, such that for every such $\sigma$

$$
\bar M\models\sigma\iff M\models\sigma'.
$$

Consequently, if the existential theory of $\bar M$ is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), then neither is the existential theory of $M$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The statement and its proof are derived here. A good expansion compares it with the interpretation of the residue field in the proof of Theorem 5.1 of the source below, with an exact locator.

## Sources

The statement and its proof are derived here; the proof is in the commit message.

- Philip Dittmann, "Two examples concerning existential undecidability in fields", *The Journal of Symbolic Logic* 90(2):552–563, 2025, doi:10.1017/jsl.2023.87, proof of Theorem 5.1, for the use of this interpretation (not read; unverified).
