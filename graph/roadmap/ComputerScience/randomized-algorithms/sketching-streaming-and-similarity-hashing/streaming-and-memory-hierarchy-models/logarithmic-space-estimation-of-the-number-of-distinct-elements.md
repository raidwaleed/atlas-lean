# Logarithmic-space constant-factor estimation of the number of distinct elements

Let $n \ge 2$ and consider streams $x_1, \dots, x_m$ of elements of $\{1, \dots, n\}$. For a nonempty stream let $F_0 \ge 1$ be the number of distinct elements, the number of values with positive [frequency](../frequency-moments-of-data-streams/freq.md). A [one-pass streaming algorithm](../frequency-moments-of-data-streams/streaming-algorithm.md) with $s$ bits of memory and $k$ random bits reads the stream once from left to right and keeps one of $2^s$ memory contents; its initial content depends on a seed of $k$ bits, drawn uniformly at random before the stream, its update on the seed, the current content and the element read, and its real output $Y$ on the seed and the final content. For every real $c > 2$ there is a natural number $K$ such that for every $n \ge 2$ some such algorithm has $s + k \le K \lfloor \log_2 n \rfloor$, so it uses $O(\log n)$ bits with the random bits counted, and its output on every nonempty stream satisfies $\Pr[Y/F_0 \notin [1/c, c]] \le 2/c$, the probability being over the seed.

An estimator of Alon, Matias and Szegedy, with their claim of this bound, is described in [Constant-factor estimation of the number of distinct elements](constant-factor-estimation-of-the-number-of.md).

## Sources

- N. Alon, Y. Matias and M. Szegedy, "The space complexity of approximating the frequency moments", *Journal of Computer and System Sciences* 58(1):137–147, 1999, Proposition 2.3 (not read; unverified)
