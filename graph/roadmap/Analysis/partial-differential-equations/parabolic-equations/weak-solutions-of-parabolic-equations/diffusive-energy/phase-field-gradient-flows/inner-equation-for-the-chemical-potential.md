# The inner equation for the chemical potential at a phase-field interface

Let $q(z)=\tanh(z/\sqrt2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md). For real numbers $V$, $a_+$ and $a_-$ the equation

$$
m''=V\,q'
$$

has a solution $m\in C^2(\mathbb R)$ with $m'(z)\to a_+$ as $z\to\infty$ and $m'(z)\to a_-$ as $z\to-\infty$ if and only if $V=\frac12(a_+-a_-)$. In that case the solutions are the functions with

$$
m'=\frac{a_++a_-}2+\frac{a_+-a_-}2\,q ,
$$

and two of them differ by a constant.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$

## Proof depends on

- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [The interface profile tends to the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)
- [Constancy from a zero right derivative](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
