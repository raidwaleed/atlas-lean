# Joint trace holding and destination law after discarding excursions

Let $X$ be a right-continuous Markov chain in continuous time with rate matrix $Q$
on a finite set $R\sqcup T$, with $R\ne\varnothing$. Write $Q_{UV}$ for the block
with rows in $U$ and columns in $V$. Suppose $-Q_{TT}$ is invertible when $T$ is
nonempty. Let $A(y,h)$ denote the probability of first entering $R$ at $h$ from
$y\in T$.

For $u,v\ge0$ define the clock, its inverse and the trace by

$$
C(u)=\int_0^u\mathbf 1_{\{X_s\in R\}}\,ds,\qquad
\tau(v)=\inf\{u\ge0:C(u)>v\},\qquad Z_v=X_{\tau(v)}.
$$

Use $\inf\varnothing=\infty$ and assign a fixed state in $R$ if the inverse is
infinite or the selected state is outside $R$. The strict inverse records the return
state at the clock value shared by departure and return.

Then $Z$ is a continuous-time Markov chain on $R$ with generator

$$
S=Q_{RR}+Q_{RT}(-Q_{TT})^{-1}Q_{TR}.
$$

If $X$ starts at $g\in R$, then $Z_0=g$ almost surely. If it starts at $y\in T$,
then $Z_0$ has law $A(y,\cdot)$. For $T=\varnothing$ the correction is zero,
$S=Q$ and $Z=X$.

For a trace started at $g\in R$, put $\lambda_g=\sum_{h\in R,\ h\ne g}S(g,h)$ and
let $W=\inf\{v>0:Z_v\ne g\}$. A return to $g$ does not count as a change.
If $\lambda_g=0$, the trace stays at $g$ forever almost surely. Otherwise $W$ is
exponential with rate $\lambda_g$ and independent of $Z_W$, which has probabilities
$S(g,h)/\lambda_g$ for $h\ne g$. Equivalently, the joint density in time is

$$
\mathbb P_g(W\in dt,\ Z_W=h)=e^{-\lambda_g t}S(g,h)\,dt
\qquad(t>0,\ h\in R\setminus\{g\}).
$$

## Depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)
- [Integrals against the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md)

## Proof depends on

- [An inverse occupation clock selects the return state](an-inverse-occupation-clock-selects-the-return-state.md)
- [Jump matrix of a rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-matrix.md)
- [Law of one step of the chain construction](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Holding times of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Early and late steps of the continuous-time chain are independent](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-indep.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

Separate the law of one departure and return from the waiting time and destination of the first actual trace change. Include states with departures but no change of trace state.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcOccupationTime` supplies the
  state occupation convention; the inverse clock above specifies which end
  of an excursion to record.
