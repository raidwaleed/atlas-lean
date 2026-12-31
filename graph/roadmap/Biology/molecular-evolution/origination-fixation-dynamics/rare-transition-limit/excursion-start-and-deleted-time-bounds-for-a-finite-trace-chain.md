# Excursion-start and deleted-time bounds for a finite trace chain

Let $X$ be a continuous-time Markov chain with rate matrix $Q$ on a finite set
$R\sqcup T$, started at $g_0\in R$. Suppose $-Q_{TT}$ is invertible when $T$ is
nonempty, where $Q_{TT}$ is the block with rows and columns in $T$. Put

$$
H_R=\inf\{s\ge0:X_s\in R\},\qquad
b=\max_{g\in R}\sum_{y\in T}Q(g,y),\qquad M=\max_{y\in T}\mathbb E_y H_R.
$$

Here $\inf\varnothing=\infty$, $\mathbb E_y$ denotes expectation starting at $y$,
and $M=0$ if $T=\varnothing$.

For $u\ge0$, let $N(u)$ count jumps from $R$ to $T$ at times at most $u$.
It counts the start of an excursion even if the chain has not returned by $u$.
The time deleted by retaining only visits to $R$ up to $u$ is

$$
D(u)=\int_0^u\mathbf 1_{\{X_s\in T\}}\,ds.
$$

Then $M$ is finite and, for every $u\ge0$,

$$
\mathbb E_{g_0}N(u)\le bu,\qquad
\mathbb E_{g_0}D(u)\le M\,\mathbb E_{g_0}N(u)\le Mbu.
$$

For $T=\varnothing$ both $N(u)$ and $D(u)$ vanish.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Number of jumps from one state to another](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-jump-count.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Expected jumps and time in a state of a finite chain, given its end state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/expectation-ctmc-jump-count-ctmc-occupat.md)
- [Transition function of a rate matrix is stochastic](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)
- [Measurability of the jump chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-chain.md)
- [Measurability of the jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-time.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

Distinguish the count of starts from the time spent outside $R$ through the observation time. Include the contribution of an unfinished excursion.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcJumpCount` and
  `ProbabilityTheory.ctmcOccupationTime` supply the counting and time conventions.
