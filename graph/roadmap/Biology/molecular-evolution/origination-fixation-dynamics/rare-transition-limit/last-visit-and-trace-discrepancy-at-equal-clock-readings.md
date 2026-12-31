# Last-visit and trace discrepancy at equal clock readings

Let $X$ be a continuous-time Markov chain with rate matrix $Q$ on a finite set
$R\sqcup T$, started at $g_0\in R$. Suppose the block $-Q_{TT}$ is invertible
when $T$ is nonempty. Write $H_R=\inf\{s\ge0:X_s\in R\}$, and set

$$
b=\max_{g\in R}\sum_{y\in T}Q(g,y),\qquad
k=\max_{g\in R}(-Q(g,g)),\qquad M=\max_{y\in T}\mathbb E_y H_R.
$$

Here $\mathbb E_y$ starts the chain at $y$, and $M=0$ for $T=\varnothing$.
For $u,v\ge0$ define the occupation clock and its inverse by

$$
C(u)=\int_0^u\mathbf 1_{\{X_s\in R\}}\,ds,\qquad
\tau(v)=\inf\{s\ge0:C(s)>v\}.
$$

Use $\inf\varnothing=\infty$. The trace $Z_v=X_{\tau(v)}$ records the return state
at the clock value shared by departure into $T$ and return to $R$. Set $Z_v=g_0$
if $\tau(v)=\infty$ or the selected state is outside $R$.

The last visit $L_u$ equals $X_u$ when $X_u\in R$. During an excursion in $T$ it
retains the state just before departure, including at the departure time.
On the same path, at the same numerical reading $u$ of the two clocks, for every
$u\ge0$ and $d>0$,

$$
\mathbb P_{g_0}(L_u\ne Z_u)\le \frac{Mbu}{d}+k\min\{u,d\}.
$$

If $T=\varnothing$, the two observations agree almost surely at every time.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Excursion-start and deleted-time bounds for a finite trace chain](excursion-start-and-deleted-time-bounds-for-a-finite-trace-chain.md)
- [An inverse occupation clock selects the return state](an-inverse-occupation-clock-selects-the-return-state.md)
- [Joint trace holding and destination law after discarding excursions](joint-trace-holding-and-destination-law-after-discarding-excursions.md)
- [Expected jumps and time in a state of a finite chain, given its end state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/expectation-ctmc-jump-count-ctmc-occupat.md)
- [Transition function of a rate matrix is stochastic](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Separate the deleted-time estimate from control of trace changes in a deterministic window. Include the left endpoint and the case $d>u$.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcJumpCount` and
  `ProbabilityTheory.ctmcOccupationTime` supply the counting and time conventions.
