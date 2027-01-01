# Last-jump identity for a minimal chain

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$ with the discrete σ-algebra: $q_{ij}\ge0$ for $i\ne j$, and $q_i=-q_{ii}=\sum_{j\ne i}q_{ij}<\infty$ for every $i\in I$. Let $X$ be its [minimal chain](../jump-and-holding-time-construction-for-minimal-ctmcs.md), and for each $i\in I$ let $\mathbb P_i$ be the [joint law](../has-minimal-ctmcinput-law.md) of the jump chain and the holding times in the jump-and-holding-time construction started at the state $i$: the jump chain $(Y_n)_{n\ge0}$ has $Y_0=i$ and the transition probabilities $q_{jk}/q_j$ from $j$ to $k\ne j$ if $q_j>0$, stays at $j$ if $q_j=0$, and given the whole jump chain the holding times are independent, the one in $Y_n$ exponential with rate $q_{Y_n}$, and infinite if this rate is $0$. Write $p_{ij}(t)=\mathbb P_i(X_t=j)$ for the transition probabilities between states of $I$. At and after explosion, $X$ is in the cemetery state outside $I$.
For every $i,j\in I$ and $t\ge 0$,

$$
p_{ij}(t)=\mathbf 1_{\{i=j\}}e^{-q_jt}
+\int_0^t e^{-q_j(t-s)}\sum_{k\in I\setminus\{j\}} p_{ik}(s)q_{kj}\,ds.
$$

The integral is a nonnegative Lebesgue integral. The identity does not require non-explosion.

## Proof sketch

The proof uses [Joint input law](../has-minimal-ctmcinput-law.md) (the jump-chain probabilities and the conditional law of the holds), [Jump times](../minimal-ctmcjump-time.md) (sums of successive holding times), [Holding-time law](../minimal-ctmcholding-measure.md) (the convention at an absorbing state), [Integrals against the exponential law](../../../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md) (the density at positive rates) and [Monotone convergence](../../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md) (integration of increasing nonnegative partial sums).

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §2.8, proof of Theorem 2.8.6, equations (2.6)–(2.7).
