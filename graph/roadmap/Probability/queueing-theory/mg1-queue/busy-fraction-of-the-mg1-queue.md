# Long-run busy fraction of an M/G/1 queue

Start an M/G/1 queue with an arrival to an empty system at time zero. Further arrivals follow a Poisson process of rate $\lambda>0$. One server works whenever work is present, serving customers in arrival order without interruption, with unlimited waiting space. Service times are independent copies of $B\ge0$, independent of arrivals. Write $b=E[B]$, where $0<b<\infty$, and assume $\rho=\lambda b<1$.

Let $A(t)$ be the total time spent serving customers in $[0,t]$. Let $P$ be the length of the first busy period, from the initial arrival until the system empties, with $P=0$ for zero initial service. Then almost surely

$$
\lim_{t\to\infty}\frac{A(t)}{t}=\frac{E[P]}{E[P]+1/\lambda}=\rho.
$$

## Expansion

Write $T_0=0$ for the initial arrival, $T_k$ for the $k$th further arrival
and $B_k$ for the service time at $T_k$. Each cycle contributes its busy
duration $P_j$ as reward, with a partial reward in $[0,P_j]$ during the cycle.

For the end $C_j=T_{K_j}$ of the $j$th complete busy and idle cycle,
formalize the workload balance identity

$$
A(C_j)=\sum_{k=0}^{K_j-1} B_k.
$$

Compare the renewal reward limit with the rate of these marks along the
cycle endpoints, without treating the selected indices as independent of the services.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Independent idle delays and regeneration at empty-system arrivals](independent-idle-delays-and-regeneration-at-empty-system-arrivals.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [Independence of Poisson interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md)
- [Mean of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)
- [Elementary renewal theorem](../../point-processes/renewal-processes/elementary-renewal-theorem.md)
- [Strong law of large numbers](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Alternating renewal uptime](../../nonparametric-survival/reliability-and-monitoring/ae-tendsto-up-time-div.md): take the up and down durations to be $P_j$ and $I_j$, allowing zero up time.
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): the mean cycle length is $E[P]+1/\lambda$.
- [Hitting times as arrival times](../../point-processes/poisson-processes/arrival-time-interarrival.md): index the arrivals after time zero by the successive sums of Poisson gaps.
- [Positivity of exponential interarrival times](../../point-processes/poisson-processes/ae-interarrival-pos.md): all these gaps are positive almost surely.
- [Change of variables formula for expected values](../../foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md): compute the mean gap from its exponential law.
- [Two members of an independent family of random variables are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md): the service times are in particular pairwise independent.
- [Work-conserving schedule](work-conserving-schedule.md): at an arrival to an empty system all earlier service demands have been met and none of the new demand has been served.
- [Workload balance](the-workload-does-not-depend-on-the-service-order.md): use the opening balance equation with initial workload $B_0$ and workload $B_{K_j}$ just after the arrival at $C_j$.
- [Rate of marks before renewal epochs](../../point-processes/renewal-processes/rate-of-marks-before-renewal-epochs.md): use the service times as marks and select the arrivals that start cycles.
- [Divergence of renewal epochs](../../point-processes/renewal-processes/ae-tendsto-arrival-time.md): the cycle endpoints go to infinity.
- [Convergence along tails in a pseudometric space](../../../Analysis/sequences-and-series/limits-of-real-sequences/pseudometric-limit.md): restrict the busy fraction limit to those endpoints.
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): use a common event of probability one for the cycle and arrival limits.
- [Uniqueness of a Hausdorff limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md): the two limits along cycle endpoints agree.

## Sources

The theorem is derived here. The reference gives the load as the fraction of time the server works, and the busy fraction in terms of the mean busy period.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §3.2, p. 25, and §4.6.1, p. 38 (not read; unverified).
