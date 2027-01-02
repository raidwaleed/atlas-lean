# Under the Möhle–Sagitov conditions, merger-pattern probabilities converge to the Λ-coalescent rates

Let $\Lambda$ be a measure on $[0, 1]$, and let a sequence of [Cannings models](../cannings-models/cannings-model.md) be given, the $N$-th of population size $N$, that satisfies the [Möhle–Sagitov conditions](mohle-sagitov-lambda.md) for $\Lambda$; under these conditions $\Lambda$ is a [probability measure](measure-real-univ-eq-one.md). Let $c_N$ be the [probability](../cannings-models/coal-prob.md) that two sampled children share a parent. Fix $b \ge 1$ and a [partition](../../partition-valued-kingman-coalescent/sample-partition.md) $\pi$ of the $b$ sample labels other than the partition into singletons. For $N \ge b$ let $P_N(\pi)$ be the [probability](../cannings-models/sample-prob.md) that $b$ distinct sampled children are grouped by common parent exactly according to $\pi$, so that two children lie in the same block of $\pi$ if and only if they have the same parent.

1. If exactly one block of $\pi$ has at least two elements, and it has $k$ elements ($2 \le k \le b$), then

    $$\frac{P_N(\pi)}{c_N} \to \lambda_{b,k} = \int_{[0,1]} x^{k-2} (1 - x)^{b-k} \, \Lambda(dx) \qquad (N \to \infty),$$

    where $\lambda_{b,k}$ is [Pitman's merger rate](../../coalescents/merger-rate.md) of $\Lambda$.
2. If at least two blocks of $\pi$ have at least two elements, then $P_N(\pi)/c_N \to 0$.

The ratio is read as $0$ at an $N$ with $c_N = 0$, by the convention $x / 0 = 0$; since $c_N > 0$ for all large $N$, this does not affect the limits. In particular the pattern-limit hypothesis of [the generator convergence lemma](generator-convergence-of-cannings-partition-chai.md) holds, with limits $\lambda_{b,k}$ in case 1 and $0$ in case 2.

## Depends on

- [Cannings model of a haploid population](../cannings-models/cannings-model.md)
- [Coalescence probability of a Cannings model](../cannings-models/coal-prob.md)
- [Probability of an event for the parents of a sample](../cannings-models/sample-prob.md)
- [Möhle–Sagitov conditions for a Λ-coalescent limit](mohle-sagitov-lambda.md)
- [Set partitions of a labeled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [Pitman's merger rate](../../coalescents/merger-rate.md)

## Proof depends on

- [Alternating sum of merger probabilities](alt-merge-sum.md)
- [Probability of a simultaneous double merger](../cannings-models/double-merge-prob.md)
- [The probability of an event for a subsample](../cannings-models/sample-prob-comp-emb.md)

## Expansion

A good expansion checks the statement against Möhle and Sagitov (2001), Theorem 2.1 (not read; unverified), and gives its own page to the one-generation estimate behind it: for $2 \le k \le b \le N$ and $\pi$ as in case 1, $P_N(\pi)$ differs from the [alternating sum](alt-merge-sum.md) $A(b, k)$ by at most $\binom{b-k}{2} D_N$, where $D_N$ is the [probability of a simultaneous double merger](../cannings-models/double-merge-prob.md).

## Sources

Convergence results of this kind are in M. Möhle and S. Sagitov, A classification of coalescent processes for haploid exchangeable population models, *Ann. Probab.* 29 (2001), 1547–1562, <https://doi.org/10.1214/aop/1015345761>, Theorem 2.1 (not read; unverified). The statement above and its proof are derived here.
