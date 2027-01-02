# Absorbed neutral Wright–Fisher paths stay absorbed

Let $X$ be a solution of the [neutral Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) ($\sigma=0$) under a probability measure $\mathbb P$, and let $\tau$ be its [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md). Then almost surely $X_s=X_\tau$ for every $s\ge\tau$. Consequently, for every $t\ge0$, the events $\{\tau>t\}$ and $\{X_t\in(0,1)\}$ differ by a null set, and $\mathbb P(\tau>t)=\mathbb P(X_t\in(0,1))$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)

## Proof depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) and the [backward generator](generator.md): for $\sigma=0$ and $f(x)=x$, $L_0f=0$, so $X$ and $1-X$ are bounded martingales with continuous paths and values in $[0,1]$.
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md): almost surely the path reaches $\{0,1\}$, so $\tau$ agrees almost surely with the genuine first hitting time $\rho=\inf\{t\ge0:X_t\in\{0,1\}\}$, with $\inf\emptyset=\infty$; the argument is carried out for $\rho$ and transferred to $\tau$ at the end.
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): $\rho$, the hitting time of the closed set $\{0,1\}$ with $\inf\emptyset=\infty$, is a stopping time (the absorption time $\tau$, with its convention $\inf\emptyset=0$, need not be one), and on $\{\rho<\infty\}$ the path is in $\{0,1\}$ at time $\rho$, by continuity.
- [Optional stopping theorem in continuous time](../../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md): for $s\ge0$ and $T>0$, with the bounded stopping times $\rho\wedge T\le(\rho+s)\wedge T$, $X_{\rho\wedge T}=\mathbb E[X_{(\rho+s)\wedge T}\mid\mathcal F_{\rho\wedge T}]$ almost surely.
- A continuous adapted process is progressive, so its value at the stopping time $\rho\wedge T$ is measurable for the stopped $\sigma$-algebra $\mathcal F_{\rho\wedge T}$; $\rho\wedge T$ and $(\rho+s)\wedge T$ are stopping times, by the truncation and shift rules, and $\{\rho\wedge T<T\}$ is in $\mathcal F_{\rho\wedge T}$; so the event $\{\rho<T,\,X_\rho=0\}=\{\rho\wedge T<T\}\cap\{X_{\rho\wedge T}=0\}$ belongs to it (Mathlib, `MeasureTheory.StronglyAdapted.isStronglyProgressive_of_continuous`, `MeasureTheory.measurable_stoppedValue`, `MeasureTheory.IsStoppingTime.min_const`, `MeasureTheory.IsStoppingTime.measurableSet_lt'`), the shift rule on the nonnegative time index being [A stopping time shifted by a constant is a stopping time](../strong-markov-property-of-the-wright-fisher-diff/is-stopping-time-add-const.md); integrating the conditional expectation over this event, and as a nonnegative function with zero integral over an event vanishes almost everywhere on it (Mathlib, `MeasureTheory.setIntegral_condExp`, `MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae`).
- Countably many $s$ and $T$ (rationals and integers), and continuity of $s\mapsto X_{\tau+s}$, to pass from each fixed $s$ to all $s\ge0$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
