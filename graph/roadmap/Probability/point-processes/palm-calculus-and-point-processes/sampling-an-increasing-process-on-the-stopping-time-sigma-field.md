# Sampling an increasing process on the stopping-time σ-algebra

Let $X$ be a real adapted process with nondecreasing right-continuous paths on a filtered probability space indexed by $[0,\infty)$. For a stopping time $R$ with values in $[0,\infty]$, put $Z=X_R$ on $\{R<\infty\}$ and $Z=0$ elsewhere. Then $Z$ is measurable for

$$\mathcal F_R=\{B\in\mathcal F:B\cap\{R\le t\}\in\mathcal F_t\text{ for all }t\ge0\}.$$

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Stopped values at stopping times with countably many values](../../martingales/stopping-times-and-martingale-problems/stopped-values-at-countably-valued-stopping-times.md): item 1 for the definition of $\mathcal F_R$ and the σ-algebra assertion only.
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Rational endpoints suffice for open lower rays](../../../MeasureTheory/measurable-spaces/borel-sets-generated-by-rational-lower-rays/rational-endpoints-suffice-for-open-lower-rays.md): test $\{Z<c\}$ for rational $c$.
- [Rational density in an Archimedean ordered field](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md): if $R<t$ and $X_R<c$, right continuity gives a rational $q$ strictly between $R$ and $t$ with $X_q<c$.
- [An enumeration of the rationals with every real as a subsequential limit](../../../Topology/not-yet-classified/universal-subsequences/exists-rat-enumeration-universal-subsequ.md): only countability is needed.
- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md): the events $\{R\le n\}$ with integer $n$ cover the finite part.

## Expansion

For $t\ge0$ one has

$$\{Z<c\}\cap\{R\le t\}=\bigl(\{R\le t\}\cap\{X_t<c\}\bigr)\cup\bigcup_{q\in\mathbb Q\cap[0,t)}\bigl(\{R\le q\}\cap\{X_q<c\}\bigr).$$

Monotonicity gives the inclusion from right to left. The term at $t$ handles $R=t$, and all terms belong to $\mathcal F_t$. Taking the union of these intersections over integer $t$ and adding $\{R=\infty\}$ when $0<c$ gives ambient measurability too.

## Sources

- The result is derived here.
