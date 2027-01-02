# A count is constant on each flat of its compensator

On a filtered probability space with right-continuous filtration containing all null sets at time zero, let $N$ be an adapted right-continuous counting process with finite counts on bounded intervals. Let $A$ be adapted, continuous and nondecreasing with $A_t\to\infty$ almost surely. Suppose $N_0=A_0=0$ and $N-A$ is a local martingale. Then, almost surely, simultaneously for all $0\le a\le b$,

$$A_a=A_b\quad\Longrightarrow\quad N_a=N_b.$$

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Intensity in a finite system of counting processes](intensity-in-a-finite-system-of-counting-processes.md): only the counting-path convention in the first paragraph, not the intensity assumption.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Greatest lower bound of a subset](../../../SetTheory/number-systems/order-completeness-of-the-real-line/greatest-lower-bound.md)

## Proof depends on

- [Existence of infima in the real line](../../../SetTheory/number-systems/order-completeness-of-the-real-line/real-infimum-existence.md)
- [Hitting times of open sets by right-continuous adapted processes](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/open-set-hitting-times-of-right-continuous-proc.md): for integer $k\ge1$ use the open ray $(k,\infty)$ to define $T_k=\inf\{t:A_t>k\}$.
- [Rational density in an Archimedean ordered field](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md): for $t>q$, the event $\{A_t>A_q\}$ is the countable union of $\{A_q<c\}\cap\{A_t>c\}$ over rational $c$; use density also inside each flat.
- [Optional times are stopping times for a right-continuous filtration](../../martingales/stopping-times-and-martingale-problems/optional-times-are-stopping-times-for-right-cont.md): the end of the flat through a deterministic time is a stopping time by the strict test below.
- [Constant times are stopping times](../../martingales/stopping-times-and-martingale-problems/constant-times-are-stopping-times.md)
- [The minimum of two stopping times is a stopping time](../../martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [Sampling a local martingale under a compensator cap](sampling-a-local-martingale-under-a-compensator-cap.md): both compared stops are at most $T_k$ and $A_{T_k}=k$ almost surely.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): take the whole space as testing event.
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): the increment of the count is nonnegative and its expectation is zero.
- [An enumeration of the rationals with every real as a subsequential limit](../../../Topology/not-yet-classified/universal-subsequences/exists-rat-enumeration-universal-subsequ.md): only countability is needed.
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): discard the union of the null sets for rational starting times and integer caps.
- [Positive integer multiples in the real line](../../../SetTheory/number-systems/archimedean-property-of-the-real-line/archimedean-positive-multiples.md): the integer cap can be taken above the observed value at $q$.

## Expansion

For each nonnegative rational $q$ set $D_q=\inf\{t\ge q:A_t>A_q\}$, with empty infimum $\infty$. For $t>q$ the event $\{D_q<t\}$ is $\{A_t>A_q\}$ by continuity and monotonicity; for $t\le q$ it is empty. On diverging paths $D_q$ and $T_k$ are finite and continuity gives $A_{D_q}=A_q$ and $A_{T_k}=k$: values before a strict crossing are at most the level and larger values occur arbitrarily close from the right.

Put $S=q\wedge T_k$ and $T=D_q\wedge T_k$. Then $S\le T$ and $A_S=A_T\le k$ almost surely. Sampling gives $\mathbb E[N_T-N_S]=0$, hence $N_T=N_S$ almost surely. On one event of probability one this holds for every pair $(q,k)$. There choose $k>A_q$ to obtain $N_{D_q}=N_q$.

If $a<b$ and $A_a=A_b$, each rational $q\in(a,b)$ has $D_q\ge b$, so $N_q=N_b$. Right continuity yields $N_a=N_b$, even for $a=0$. This rules out a jump at the right end of a nontrivial flat, not a jump at its left end.

## Sources

- The result is derived here.
