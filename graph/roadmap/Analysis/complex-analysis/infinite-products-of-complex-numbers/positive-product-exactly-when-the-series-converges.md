# An infinite product of factors $1-a_n$ with $0\le a_n<1$ is positive exactly when $\sum a_n$ converges

Let $(a_n)_{n\ge1}$ be a sequence of real numbers with $0\le a_n<1$ for every $n$. Then the products

$$
P_N=\prod_{n=1}^{N}(1-a_n)
$$

have a limit $P$ with $0\le P\le1$ as $N\to\infty$, and $P>0$ if and only if the series $\sum_{n\ge1}a_n$ converges.

## Expansion

*The limit exists.* Since $0<1-a_n\le1$, the numbers $P_N$ are positive and at most $1$, and the sequence $(P_N)$ is nonincreasing. So it has a limit $P$, and $0\le P\le1$.

*If the series diverges, then $P=0$.* The terms $a_n$ are not negative, so the partial sums of a divergent series $\sum a_n$ tend to infinity. By $1-a_n\le e^{-a_n}$ we have $0<P_N\le\exp\bigl(-\sum_{n=1}^{N}a_n\bigr)$, and the right-hand side tends to $0$.

*If the series converges, then $P>0$.* Choose an integer $K\ge0$ with $\sum_{n=K+1}^{N}a_n\le\frac12$ for all $N>K$. Finitely many numbers $t_i\in[0,1]$ satisfy $\prod_i(1-t_i)\ge1-\sum_i t_i$. For no numbers both sides are $1$. If the inequality holds for some numbers $t_i$, and $p=\prod_i(1-t_i)\le1$ and $s=\sum_i t_i$, then for one more number $t\in[0,1]$ the new product is $p(1-t)=p-pt\ge(1-s)-t$, so the inequality holds for them too. Hence, for $N>K$,

$$
P_N=P_K\prod_{n=K+1}^{N}(1-a_n)\ge P_K\Bigl(1-\sum_{n=K+1}^{N}a_n\Bigr)\ge\tfrac12P_K,
$$

where $P_0=1$ is the empty product. So $P\ge\frac12P_K>0$.

This proof is not part of the statement.

- Source-check: look in Knopp's book for the products of factors $1-a_n$ with $0\le a_n<1$, compare the statement with it and give the place.

## Depends on

- [Convergence to a real limit](../../sequences-and-series/limits-of-real-sequences/limit.md)

## Proof depends on

- [Convergence criterion for monotone real sequences](../../sequences-and-series/limits-of-real-sequences/monotone-convergence.md)
- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): with $x=-a_n$.
- [Growth of the real exponential at positive infinity](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/tendsto-exp-at-top.md): so $e^{-s}=1/e^{s}$ tends to $0$ as $s\to+\infty$.
- [Products of `1 - a` vanish](../../../ComputerScience/machine-learning/reinforcement-learning/stochastic-approximation-and-q-learning/stochastic-approximation-and-temporal-difference/tendsto-prod-one-sub-of-tendsto-sum.md): the case of a divergent series, with indices from $0$.
- [One sub prod one sub le sum](../../../GameTheory/mechanism-design/simple-versus-optimal-mechanisms/one-sub-prod-one-sub-le-sum.md): the inequality for finitely many numbers $t_i$.

## Sources

- K. Knopp, *Theory and Application of Infinite Series*, 2nd English ed., Blackie & Son, 1951 (not read; unverified).
