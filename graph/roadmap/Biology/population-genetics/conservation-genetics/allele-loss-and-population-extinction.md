# Allele loss and extinction in a neutral clonal Galton–Watson population

Let $N,k$ be integers with $0<k<N$. Start a [neutral clonal population](neutral-clonal-type-counts.md)
with $k$ haploid founders of type $A$ and $N-k$ of type $a$. Every individual
independently produces offspring with the same law $\nu$ on $\mathbb N$,
irrespective of type. Each child inherits its parent's type. There is no
mutation, mating or selection.

Let $q$ be the [extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
of one founder's line. Write $Z_n^A$ and $Z_n^a$ for the counts of the two
types in generation $n$, starting at $n=0$. The time of loss of $A$ and the
population extinction time are

$$\tau_A=\inf\{n:Z_n^A=0\},\qquad
\tau_E=\inf\{n:Z_n^A+Z_n^a=0\},$$

with $\inf\varnothing=\infty$. On every path $\tau_A\le\tau_E$, and

$$\mathbb P(\tau_A<\infty)=q^k,\qquad
\mathbb P(\tau_E<\infty)=q^N,\qquad
\mathbb P(\tau_A<\infty,\ \tau_E=\infty)=q^k-q^N.$$

Allele loss is strictly more probable than population extinction exactly
when $0<q<1$. Both probabilities are zero when $q=0$ and one when $q=1$.
For $\nu\ne\delta_1$, a mean offspring number at most one implies $q=1$.
For the point mass $\delta_1$ at one child, $q=0$. These statements make
no comparison of finite expected loss times.

## Depends on

- [Neutral clonal type counts and loss times](neutral-clonal-type-counts.md)
- [Galton–Watson extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
- [Mean offspring number](../../../Probability/branching-processes/galton-watson-process/mean.md)

## Proof depends on

- [Loss probability for a fixed set of clonal founder types](loss-probability-for-a-fixed-set-of-clonal-founder-types.md): applied to $S=\{A\}$, carried by $k$ founders, and to $S=\{A,a\}$, carried by all $N$ founders, $\mathbb P(\tau_A<\infty)=q^k$ and $\mathbb P(\tau_E<\infty)=q^N$.
- Pathwise: $Z_n^A\le Z_n^A+Z_n^a$, so at $n=\tau_E<\infty$ also $Z_n^A=0$ and $\tau_A\le\tau_E$; hence $\{\tau_E<\infty\}\subseteq\{\tau_A<\infty\}$ (plain text).
- [Removing a subset of finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/finite-measure-difference.md): the event $\{\tau_E<\infty\}=\bigcup_n\{Z_n^A+Z_n^a=0\}$ is a countable union of zero-count events of the measurable generation counts, hence measurable (Mathlib, `measurableSet_singleton`, `MeasurableSet.iUnion`), and it lies in $\{\tau_A<\infty\}$, so on the probability space $\mathbb P(\tau_A<\infty,\ \tau_E=\infty)=\mathbb P(\tau_A<\infty)-\mathbb P(\tau_E<\infty)=q^k-q^N$ (Mathlib, `MeasureTheory.measureReal_sdiff`).
- [Adding exponents in a monoid](../../../GroupTheory/semigroups-and-monoids/monoid-structure-and-transport/monoids/adding-exponents-in-a-monoid.md): $q^N=q^kq^{N-k}$, so $q^k-q^N=q^k(1-q^{N-k})$. For $0<q<1$ this is positive, as $q^k>0$ (Mathlib, `pow_pos`) and $q^{N-k}<1$ for the positive exponent $N-k$ (Mathlib, `pow_lt_one₀`, `mul_pos`); at $q=0$ both powers vanish as $k$ and $N$ are positive (Mathlib, `zero_pow`), and at $q=1$ both are $1$ (Mathlib, `one_pow`).
- [Galton–Watson extinction criterion](../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md): for $\nu\ne\delta_1$, that is $\nu(\{1\})\ne1$, a mean at most one gives $q=1$.
- A probability law $\nu$ on $\mathbb N$ with $\nu(\{1\})=1$ gives mass $0$ to every $\{j\}$ with $j\ne1$, as the total mass is one, so it equals $\delta_1$, the two measures agreeing on singletons of the countable space $\mathbb N$ (Mathlib, `MeasureTheory.Measure.ext_of_singleton`); [Point mass on a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md) gives the masses of $\delta_1$. Hence $\nu\ne\delta_1$ exactly when $\nu(\{1\})\ne1$.
- [Series form of the probability generating function](../../../Probability/characteristic-functions/probability-generating-functions/pgf-eq-tsum.md): for $\nu=\delta_1$, $f(s)=\sum_k\nu(\{k\})s^k=s$.
- [Extinction probability as the least fixed point](../../../Probability/branching-processes/galton-watson-process/is-least-extinction-prob.md): for $\nu=\delta_1$ every $s\in[0,1]$ is a fixed point of $f(s)=s$, and the least one is $0$, so $q=0$.

## Expansion

- Formalize the statement, derived here.

## Sources

- R. Lande, "Genetics and demography in biological conservation", Science 241 (1988), 1455--1460, <https://doi.org/10.1126/science.3420403>, abstract (distinct demographic and genetic effects). The neutral clonal branching model and formulas are independently derived here; genetic feedback on demography and future adaptability remain separate models.
