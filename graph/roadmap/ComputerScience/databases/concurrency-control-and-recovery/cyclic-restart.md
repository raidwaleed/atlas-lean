# Cyclic restart in priority-based deadlock prevention

A lock, requested or held, belongs to a transaction, concerns an item and has a
[mode](../two-phase-locking/lock-mode.md), shared (a read lock) or exclusive (a write lock). A
request conflicts with a lock held by another transaction if both concern the same item and
at least one is a write lock. Each attempt of a transaction carries a priority, assigned to it
by the system when the attempt begins. The priorities come from a preordered set, and $p$ is
lower than $q$, and $q$ higher than $p$, when $p\le q$ and not $q\le p$. On a conflict, a
priority-based scheduler compares the requester with the holder, each with the priority of its
current attempt. It lets the requester wait if its priority is higher than the holder's and
aborts it otherwise, also when the two priorities are equal.

An attempt has a start time and a finish time, which are natural numbers, and does not finish
before it starts. It ends either with its completion or with a request for a lock, made by its
transaction with the priority of the attempt and compared with one held lock.

Let $t$ be a transaction and take an infinite sequence of attempts, numbered $0,1,2,\dots$. In
this sequence $t$ suffers **cyclic restart** (or **livelock**) when, for every $i$, attempt $i$ is
an attempt of $t$, it ends with a request that the scheduler aborts, and attempt $i+1$ starts
strictly after attempt $i$ finishes. So $t$ keeps executing new attempts but never completes: on
each attempt it is aborted at a lock request because its priority is not higher than the
holder's, and then restarts.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, [*Concurrency Control and Recovery in Database Systems*](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter3.pdf#page=38), Addison-Wesley, 1987, §3.2, p. 50 (conflicting locks), and §3.11, pp. 84–85 (priority comparison and cyclic restart).
