# The hyperbolic bound for rate-monotonic scheduling

Let $\tau_1, \dots, \tau_n$, with $n \ge 0$, be independent tasks of the [Liu–Layland periodic task model](../periodic-task-model/the-liu-layland-periodic-task-model.md) in discrete time, and let one processor run only these tasks. Task $\tau_i$ has a run-time $C_i$ and a period $T_i$, both positive integers, and utilization $U_i = C_i/T_i$. Its phase, a natural number, is the time of its first request, and it makes one request every $T_i$ slots from then on. Each request must receive $C_i$ slots by the next request of its task; otherwise it overflows and is dropped.

In each slot the rate-monotonic algorithm runs, among the tasks with an unfinished request, the one of shortest period, breaking ties by the least index, and idles if there is none (see [Preemptive priority-driven schedules](../periodic-task-model/produce-schedule.md)). If

$$
\prod_{i=1}^{n} (U_i + 1) \le 2,
$$

then the task set is schedulable by the rate-monotonic algorithm whatever the phases: for every choice of the phases, no request ever overflows.

The test needs only the utilizations, as the [rate-monotonic utilization bound](../the-rate-monotonic-utilization-bound.md) $\sum_i U_i \le n(2^{1/n} - 1)$ does, and accepts every task set that bound accepts: by the inequality of arithmetic and geometric means, $\prod_i (U_i + 1) \le (1 + \frac{1}{n}\sum_i U_i)^n \le 2$ whenever $\sum_i U_i \le n(2^{1/n} - 1)$. With no tasks there is no request to overflow, division by zero gives zero, and the product and the power are both $1$.

## Sources

- E. Bini, G. C. Buttazzo and G. M. Buttazzo, "Rate monotonic analysis: the hyperbolic bound", *IEEE Transactions on Computers* 52(7):933–942, 2003, Section 2, Theorem 1 and its proof.
