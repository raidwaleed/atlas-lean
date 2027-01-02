# Reachability probability of a finite Markov chain by first-hit path sums

Let $S$ be a finite set and let $P$ be a matrix of rational numbers $P(s,t) \ge 0$, $s, t \in S$, with $\sum_{t \in S} P(s,t) = 1$ for every $s \in S$. Let $A, B \subseteq S$. For $n \ge 0$, a *path* with $n$ steps is a sequence $p = (p_0, \dots, p_n)$ of elements of $S$, and its *weight* is

$$w(p) = \prod_{i=0}^{n-1} P(p_i, p_{i+1}),$$

so $w(p) = 1$ for $n = 0$. A path $(p_0, \dots, p_n)$ *hits $B$ through $A$* when there is an index $k \le n$ with $p_k \in B$ and $p_j \in A \setminus B$ for every $j < k$. For $s \in S$, let $h_n(s)$ be the sum of $w(p)$ over the paths $p$ with $n$ steps that have $p_0 = s$ and hit $B$ through $A$. The *reachability probability* of $B$ through $A$ from $s$ is

$$r_{A,B}(s) = \sup_{n \ge 0} h_n(s).$$

See [The until equation for first-hit path sums](until-equation-for-first-hit-path-sums.md) and [Nonnegative solutions of the until inequality on a finite Markov chain](nonnegative-solutions-of-the-until-inequality.md).

## Remarks

For all $n \ge 0$ and $s \in S$, $0 \le h_n(s) \le h_{n+1}(s) \le 1$. So the supremum is the limit of $h_n(s)$ as $n \to \infty$, and it lies in $[0,1]$. This is not part of the definition.

See [Until probability is the least fixed point](until-probability-is-the-least-fixed-point.md) for the until probability under the path measure of a countable, finitely branching chain.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Chapter 10 (background).
- I. Tkachev and A. Abate, “Characterization and computation of infinite-horizon specifications over Markov processes”, *Theoretical Computer Science* 515 (2014), pp. 1–18, [doi:10.1016/j.tcs.2013.09.032](https://doi.org/10.1016/j.tcs.2013.09.032). In the [authors’ copy](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf): §2.2, p. 4 (unbounded until as reach-avoid).
