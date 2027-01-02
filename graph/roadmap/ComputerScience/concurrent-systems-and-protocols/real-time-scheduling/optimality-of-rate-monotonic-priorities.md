# Optimality of rate-monotonic priorities

Consider a finite set of [periodic tasks](periodic-task-model/periodic-task.md) $\tau_i$, linearly ordered by an index, in the [Liu–Layland periodic task model](periodic-task-model/the-liu-layland-periodic-task-model.md) (over intervals in which no non-periodic routine runs). Time is discrete. Each task has a run-time $C_i \ge 1$, a period $T_i \ge 1$ and a phase $\varphi_i \ge 0$, all integers. Its requests are made at the times $\varphi_i + kT_i$ for $k = 0, 1, 2, \dots$, and the deadline of a request is the time of the next request for the same task.

A [fixed-priority assignment](periodic-task-model/is-fixed-priority.md) gives each task one priority in a linearly ordered set, a smaller value being a higher priority. [Its schedule](periodic-task-model/produce-schedule.md) runs in each slot the task of the pending request of highest priority, breaks ties by the least index, and idles only if no request is pending. A request that has not received $C_i$ slots by its deadline is dropped. The schedule is feasible if every request receives $C_i$ slots by its deadline.

**Theorem.** If some fixed-priority assignment, the same for all phases, yields a feasible schedule whatever the phases of the tasks, then the rate-monotonic assignment, which gives each task its period as priority and so gives higher priority to tasks with shorter periods, also yields a feasible schedule whatever the phases.

See [The critical instant theorem](the-critical-instant-theorem.md).

## Remarks

The source's claims beyond the statement above. Liu and Layland take time to be continuous (see [the page on the model](periodic-task-model/the-liu-layland-periodic-task-model.md)).

## Sources

- C. L. Liu and J. W. Layland, "Scheduling algorithms for multiprogramming in a hard-real-time environment", *Journal of the ACM* 20(1):46–61, 1973, Section 4, Theorem 2
