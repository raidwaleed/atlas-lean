# Conditional mean slowdown in the M/G/1 processor-sharing queue

One server of speed $1$ is shared equally: while $n \ge 1$ jobs are present, each of them receives service at rate $1/n$. Jobs arrive in a [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) of rate $\lambda > 0$. Their service requirements are independent of each other and of the arrival process, and have a common distribution function $G$ with $G(0) = 0$ and mean $m \in (0, \infty)$. Suppose that $\rho = \lambda m < 1$.

At time $0$ a job with a fixed service requirement $x > 0$ joins the queue. Suppose that it finds the queue in equilibrium, in the following sense. The number of jobs that it finds is $n$ with probability $(1 - \rho) \rho^n$ for $n = 0, 1, 2, \dots$. Given this number, the remaining service requirements of these jobs are independent, and each has the [equilibrium residual distribution](../../../Probability/queueing-theory/mg1-queue/residual-service-time-seen-by-a-random-arrival.md) of $G$, with density $(1 - G(t)) / m$ on $[0, \infty)$. The arrivals after time $0$ and their service requirements are independent of all this.

Let $T(x)$ be the time at which the job of size $x$ has received its whole service requirement. Then

$$E[T(x)] = \frac{x}{1 - \rho}.$$

So the mean slowdown $E[T(x)] / x = 1 / (1 - \rho)$ does not depend on $x$, and it depends on $G$ only through the mean $m$. The second moment of $G$ may be infinite.

## Expansion

Measure time by the service $u$ that the job of size $x$ has received. While $n$ other jobs are present, an increase $du$ of $u$ takes the time $(1 + n) \, du$, each other job also receives the service $du$, and new jobs arrive at rate $\lambda (1 + n)$ with respect to $u$. So on this scale the process is the same as if every job present, the observed one included, had children at rate $\lambda$ during its service, independently of the others. Let $h(u)$ be the mean number of jobs present, the observed one included, when it has received the service $u < x$. Then $E[T(x)] = \int_0^x h(u) \, du$, and counting the jobs found at time $0$ and the later ones gives

$$h(u) = 1 + \frac{\rho}{1 - \rho} \bigl( 1 - G_e(u) \bigr) + \lambda \int_0^u h(s) \bigl( 1 - G(u - s) \bigr) \, ds, \qquad G_e(u) = \frac1m \int_0^u (1 - G(t)) \, dt.$$

Without departures the mean number of jobs present would be $e^{\lambda u} / (1 - \rho)$, so $h$ is locally bounded. The constant $1 / (1 - \rho)$ solves the equation, and it is the only locally bounded solution because $\lambda \int_0^\infty (1 - G(t)) \, dt = \rho < 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Kleinrock for the mean response time of a job of given size under processor sharing, compare the statement with it, in particular the assumptions on the service distribution, and give the place.

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Residual service time seen by a random arrival](../../../Probability/queueing-theory/mg1-queue/residual-service-time-seen-by-a-random-arrival.md)
- [Insensitive equilibrium law of a symmetric queue](../queueing-networks/symmetric-queue-insensitive-equilibrium.md), for the law of the number of jobs in equilibrium

## Proof depends on

- [Superposition](../../../Probability/point-processes/poisson-processes/add.md)
- [Independent Poisson clocks for counting processes without common jumps](../../../Probability/point-processes/palm-calculus-and-point-processes/independent-poisson-clocks-for-counting-processes-without-common-jumps.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- L. Kleinrock, *Queueing Systems, Volume II: Computer Applications*, Wiley, 1976 (not read; unverified).
- M. Harchol-Balter, *Performance Modeling and Design of Computer Systems: Queueing Theory in Action*, Cambridge University Press, 2013 (not read; unverified).
