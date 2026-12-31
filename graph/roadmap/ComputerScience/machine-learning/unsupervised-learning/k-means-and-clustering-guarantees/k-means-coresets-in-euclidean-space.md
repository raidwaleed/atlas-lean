# Coresets for k-means clustering in Euclidean space

Let $d, k, n \ge 1$ be integers and $0 < \varepsilon \le 1$, and let $x_1, \dots, x_n$ be points of $\mathbb{R}^d$, not necessarily distinct. Write $\|\cdot\|$ for the Euclidean norm. Then there are a set $S \subseteq \{x_1, \dots, x_n\}$ and positive integer weights $w(s)$, $s \in S$, with $\sum_{s \in S} w(s) = n$ and

$$|S| \le k \Bigl( 2 + \tfrac{1}{2} \log_2 n \Bigr) \Bigl( \frac{28}{\varepsilon} \Bigr)^{d},$$

such that for every nonempty set $C \subset \mathbb{R}^d$ of at most $k$ centres

$$(1 - \varepsilon) \sum_{i=1}^{n} \min_{c \in C} \|x_i - c\|^2 \le \sum_{s \in S} w(s) \min_{c \in C} \|s - c\|^2 \le (1 + \varepsilon) \sum_{i=1}^{n} \min_{c \in C} \|x_i - c\|^2 .$$

A weighted set $S$ with the last property is called a coreset, with error $\varepsilon$, for the $k$-means problem of the points.

## Remarks

The sum over $i$ is the least value of the [k-means cost](../k-means-clustering/cost.md) with the centres in $C$, over the assignments of the points to these centres.

## Expansion

Let $C^*$ be a set of at most $k$ centres with the least cost, and call this cost $V$. If $V = 0$, there are at most $k$ distinct points, and $S$ consists of these with their multiplicities. Otherwise put $R = \sqrt{V/n}$. Assign each $x_i$ to one nearest centre in $C^*$; it lies within $\sqrt{n} \, R$ of this centre. Treat the points of each centre separately: around the centre take the ball of radius $R$ and the disjoint rings between the radii $2^{i-1} R$ and $2^i R$, for $1 \le i \le \lceil \frac{1}{2} \log_2 n \rceil$. Cut the ball, and each ring, into at most $(1 + 4/\delta)^d$ pieces whose diameter is at most $\delta$ times the outer radius, with $\delta = \varepsilon / (3 \sqrt{5})$; a volume comparison shows that this is possible. Move all points of a piece to one point of the family in it. The sum of the squared distances moved is at most $5 \delta^2 V$. The distance to the nearest centre of a set $C$ is $1$-Lipschitz, so by Minkowski's inequality the square root of the cost of $C$ changes by at most $\sqrt{5} \, \delta \sqrt{V}$, which is at most $\varepsilon/3$ times the square root of the cost of $C$ for the points themselves. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Har-Peled and Mazumdar for the construction of coresets for k-means clustering, compare the statement and its size with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Har-Peled and S. Mazumdar, "On coresets for k-means and k-median clustering", *Proceedings of the 36th Annual ACM Symposium on Theory of Computing* (STOC 2004), 291–300 (not read; unverified).
