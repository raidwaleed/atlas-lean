# Upper bounds on the throughput of an observed closed system

A closed system with $N \ge 1$ customers and resources $1, \dots, K$, where $K \ge 1$, is [observed over an interval](operational-quantities-of-an-observation-interval.md) of length $T > 0$. At every time of the interval each customer is either thinking or present at exactly one resource, where it waits or is served. Each customer changes between these conditions finitely often. Resource $k$ is busy during a total time $B_k \in [0, T]$, a sum of lengths of finitely many intervals, and at each time at which it is busy at least one customer is present there.

Let $C > 0$ be the number of system completions in the interval, and let $J \ge 0$ be the thinking time in the interval, summed over all customers. Write

$$X = \frac{C}{T}, \qquad Z = \frac{J}{C}, \qquad D_k = \frac{B_k}{C}, \qquad D = \sum_{k=1}^K D_k, \qquad D_{\max} = \max_{1 \le k \le K} D_k$$

for the [system throughput](system-throughput.md), the average think time, the [service demands](service-demand.md), their sum and the largest of them. Then

$$X D_{\max} \le 1 \qquad \text{and} \qquad X (D + Z) \le N.$$

So if $D_{\max} > 0$, then

$$X \le \min \Bigl( \frac{1}{D_{\max}}, \; \frac{N}{D + Z} \Bigr).$$

No assumption is made on probability laws, on the order of service or on the state of the system at the ends of the interval.

## Expansion

The first bound holds because $X D_k = B_k / T$ is the utilization of resource $k$, which is at most $1$. For the second, sum over the customers the time that each spends in the interval; this gives $N T$. It is the thinking time $J$ plus the time spent at the resources, and the time that customers spend at resource $k$ is at least $B_k$, since someone is present whenever the resource is busy. So $N T \ge J + \sum_k B_k = C (Z + D)$, and division by $T$ gives the bound. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Lazowska, Zahorjan, Graham and Sevcik for the asymptotic bounds on throughput, compare the statement and its meaning of the think time with it and give the place.

## Depends on

- [Operational quantities of an observation interval](operational-quantities-of-an-observation-interval.md)
- [System throughput of an observation interval](system-throughput.md)
- [Service demand at a resource](service-demand.md)

## Proof depends on

- [The utilization law](the-utilization-law.md)

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984 (not read; unverified).
- P. J. Denning and J. P. Buzen, "The operational analysis of queueing network models", *ACM Computing Surveys* 10 (1978), 225–261 (not read; unverified).
