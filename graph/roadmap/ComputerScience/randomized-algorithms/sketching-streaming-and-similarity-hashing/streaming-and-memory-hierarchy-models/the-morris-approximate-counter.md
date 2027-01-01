# The Morris approximate counter

The *Morris counter* approximately counts the number $n$ of tokens in a stream. It keeps one register $x \in \mathbb{N}$, initially $0$. On each token it draws a fresh Bernoulli coin: with probability $2^{-x}$ it increments $x$ to $x + 1$, and otherwise it leaves $x$ unchanged. Its estimate of $n$ is $\hat n = 2^x - 1$. After $n$ tokens the register has some law on $\{0, 1, \dots, n\}$, since it takes at most one unit step per token.

**Theorem.** For every $n \ge 0$, the doubling observable $C_n = 2^x$ after $n$ tokens has expectation

$$
\mathbb{E}[C_n] = n + 1 .
$$

## Remarks

Chakrabarti deduces from this mean that $2^x - 1$ is an [unbiased estimator of $n$](integral-estimate.md) (Section 4.3), and gives the [variance of $C_n$](variance-value.md) in the same lemma (Lemma 4.3.1). Section 4.4 amplifies the basic estimator by a [median of means](median-failure.md) and limits the size of the stored register, which leads to the space bound of Theorem 4.4.2; the [register space](register-array-card-le.md) has its own page.

To limit a register, the notes abort when it would exceed $2\log m$, where $m$ bounds the stream length. Take the logarithm to base $2$ and $m \ge 2$. Then, as $m$ grows, each register needs only $O(\log\log m)$ bits. A register never decreases, so without this limit it passes the threshold within $n \le m$ tokens only if $C_n > m^2$, which by Markov's inequality has probability at most $(n+1)/m^2$. Suppose that an estimate from $r$ registers without the limit fails with probability at most $\delta$. If every abort counts as a failure, the version with the limit fails with probability at most $\delta + r(m+1)/m^2$, which is $\delta + o(1)$ for fixed $r$. The linked bound for the median uses another rule: it caps each register at a level that depends on the number of registers per block, and its failure probability is at most $\delta$ without an extra term.

## Sources

- A. Chakrabarti, *Data Stream Algorithms*, lecture notes, Dartmouth College (update of 1 July 2025), <https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>, Unit 4: Algorithm 5 (the Morris counter), Algorithm 6 (the equivalent doubling formulation), Section 4.3 and Lemma 4.3.1 ($\mathbb{E} C_n = n + 1$ and $\operatorname{Var} C_n = n(n - 1)/2$, with proof), Lemma 4.4.1 (median of means), and Theorem 4.4.2 (an $(\varepsilon, \delta)$-estimation in $O(\log\log m \cdot \varepsilon^{-2}\log\delta^{-1})$ space).
