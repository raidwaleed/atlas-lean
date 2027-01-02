# First passage times and the running maximum of a simple random walk

A walk on the integers that starts at zero and has steps $\pm1$ cannot jump over an integer level. So, for every positive integer level, it has reached the level by time $n$ exactly when its running maximum at time $n$ is at least the level.

## Statement

Let $(S_k)_{k\ge0}$ be a sequence of integers with $S_0=0$ and $|S_k-S_{k-1}|=1$ for every integer $k\ge1$, for instance a path of the fair simple random walk. For an integer $n\ge0$ let

$$
M_n=\max_{0\le k\le n}S_k
$$

be its [running maximum](running-maximum.md), which includes time zero, and for an integer $a\ge1$ let

$$
T_a=\min\{k\ge0 : S_k=a\},\qquad \min\emptyset=\infty,
$$

be its [first passage time](first-passage-time.md) to $a$. Then, for all integers $n\ge0$ and $a\ge1$,

$$
T_a\le n\quad\Longleftrightarrow\quad M_n\ge a.
$$

For a random walk whose [positions](walk-position.md) are $S_0=0$ and $S_k=\xi_1+\cdots+\xi_k$, with random steps $\xi_i\in\{-1,+1\}$, this says that the events $\{T_a\le n\}$ and $\{M_n\ge a\}$ are equal. No independence or fairness of the steps is needed.

## Proof sketch

If $T_a\le n$, then $M_n\ge S_{T_a}=a$. Conversely, let $M_n\ge a$, and let $k\le n$ be the least index with $S_k\ge a$. Since $S_0=0 < a$, we have $k\ge1$ and $S_{k-1}\le a-1$, so $S_k\le a$. Hence $S_k=a$ and $T_a\le k\le n$.

## Remarks

- **Range and parity.** For every $k\ge0$, $S_k\equiv k\pmod 2$ and $|S_k|\le k$. For every $n\ge0$, $\max(0,S_n)\le M_n\le n$ and $M_{n+1}-M_n\in\{0,1\}$. A finite value of $T_a$ satisfies $T_a\ge a$ and $T_a\equiv a\pmod 2$; in particular $T_a=0$ never occurs.
- **Stopping time.** For a random walk, the event $\{T_a\le n\}=\{M_n\ge a\}$ depends only on $\xi_1,\dots,\xi_n$, so $T_a$ is a stopping time for the natural filtration $\mathcal F_n=\sigma(\xi_1,\dots,\xi_n)$. The statement does not say that $T_a < \infty$ almost surely.
- **Counting paths.** When the steps are independent and take the values $\pm1$ with probability $\tfrac12$ each, every path of length $n$ has probability $2^{-n}$, so events such as $\{M_n\ge a,\ S_n=b\}$ are measured by counting paths; see [Finite path counting](finite-path-counting.md). The [reflection principle](discrete-reflection-principle.md) rests on this: reflecting a path after time $T_a$ is a bijection between sets of paths, so it preserves probabilities. It leads to the [distribution of the maximum](maximum-distribution-of-fair-simple-walk.md). When the steps are independent and each takes the value $+1$ with the same probability $p\ne\tfrac12$, the paths of a given length $n\ge1$ do not all have the same probability, and the counting rule fails.

## Depends on

- [Walk Position](walk-position.md)
- [Running Maximum](running-maximum.md)
- [First Passage Time](first-passage-time.md)

## Proof depends on

None.

## Sources

- Kyle Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*, [The Simple Random Walk, The Maximum Position](https://www.randomservices.org/random/bernoulli/Walk.html).
- William Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, third edition, Wiley, 1968, chapter III (Fluctuations in Coin Tossing and Random Walks).
