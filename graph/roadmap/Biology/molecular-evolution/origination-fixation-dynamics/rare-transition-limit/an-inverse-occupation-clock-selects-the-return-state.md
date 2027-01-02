# An inverse occupation clock selects the return state

Let $X$ be a right-continuous Markov chain in continuous time with rate matrix $Q$
on a finite set $R\sqcup T$, with $R\ne\varnothing$. Assume the block $-Q_{TT}$
with rows and columns in $T$ is invertible when $T$ is nonempty. For $u,v\ge0$ put

$$
C(u)=\int_0^u\mathbf 1_{\{X_s\in R\}}\,ds,\qquad
\tau(v)=\inf\{u\ge0:C(u)>v\},\qquad \inf\varnothing=\infty.
$$

From every starting state, almost surely $C(u)\to\infty$ as $u\to\infty$ and the
following properties hold simultaneously for all $v\ge0$. The inverse $\tau$ is finite
and right-continuous, and

$$
C(\tau(v))=v,\qquad X_{\tau(v)}\in R.
$$

If the chain leaves $R$ at time $a$ and first returns at time $b>a$, then
$\tau(C(a))=b$: the value shared by the whole flat interval selects the return
state. In particular $\tau(0)$ is the first entrance time into $R$, including
when the chain starts in $T$. It is zero for a start in $R$. If $T=\varnothing$,
then $C$ and $\tau$ are both the identity.

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Time spent in a state](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/markov-jump-counts-and-markov-rewards/ctmc-occupation-time.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Holding times of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md)
- [Law of one step of the chain construction](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-step-measure.md)
- [Path value between consecutive jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Joint measurability of the chain path in time and steps](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path-uncurry.md)
- [Non-explosion](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Strong Markov property at jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-ctmc-path-jump-time-a.md)

## Expansion

Distinguish divergence of the retained time from the pathwise inverse at flat intervals, including an initial interval outside $R$.

## Sources

- Derived here. ATLAS `ProbabilityTheory.ctmcOccupationTime` supplies the
  state occupation convention; the inverse clock above specifies which end
  of an excursion to record.
