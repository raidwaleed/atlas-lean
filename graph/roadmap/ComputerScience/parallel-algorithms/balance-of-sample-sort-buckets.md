# Balance of the buckets of sample sort with oversampling

Let $x_1 < x_2 < \cdots < x_n$ be $n \ge 1$ distinct keys of a totally ordered set, and let $p \ge 1$ (the number of buckets) and $s \ge 1$ (the oversampling factor) be integers. Draw $ps$ keys from $\{x_1, \dots, x_n\}$, independently and uniformly, with repetition allowed, and let $z_1 \le z_2 \le \cdots \le z_{ps}$ be the drawn keys in order. The *splitters* are $z_s, z_{2s}, \dots, z_{(p-1)s}$. They divide the $n$ keys into $p$ *buckets*: for $1 \le j \le p$, the bucket $B_j$ consists of the keys $x$ with $z_{(j-1)s} < x \le z_{js}$, where the lower condition is left out for $j = 1$ and the upper condition is left out for $j = p$.

Then for every real number $\alpha > 1$

$$\Pr\Bigl(\max_{1 \le j \le p} |B_j| > 1 + \frac{\alpha n}{p}\Bigr) \le n \exp\Bigl(-\frac{(\alpha - 1)^2}{2 \alpha}\, s\Bigr).$$

In particular, if $c > 0$ and $s \ge 4 (c + 1) \ln n$, then with probability at least $1 - n^{-c}$ no bucket has more than $1 + 2n/p$ keys.

## Expansion

If a bucket has more than $1 + \alpha n / p$ keys, then its $L = \lceil \alpha n / p \rceil$ smallest keys are $L$ consecutive keys of the input that contain at most $s$ of the drawn keys, counted with repetition. For a fixed set of $L$ consecutive keys the expected number of drawn keys in it is at least $\alpha s$, and Chernoff's bound for the lower tail bounds the probability that at most $s$ are drawn. There are at most $n$ such sets. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Blelloch and others for the bound on the largest bucket of sample sort, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Sources

- G. E. Blelloch, C. E. Leiserson, B. M. Maggs, C. G. Plaxton, S. J. Smith and M. Zagha, "A comparison of sorting algorithms for the Connection Machine CM-2", in *Proceedings of the Third Annual ACM Symposium on Parallel Algorithms and Architectures (SPAA 1991)*, 3–16 (not read; unverified).
- W. D. Frazer and A. C. McKellar, "Samplesort: a sampling approach to minimal storage tree sorting", *Journal of the ACM* 17(3) (1970), 496–507 (not read; unverified).
