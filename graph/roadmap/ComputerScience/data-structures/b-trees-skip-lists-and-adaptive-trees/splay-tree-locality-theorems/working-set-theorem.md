# Working-set theorem for splay trees

For every splay tree on a key set of size $n$ and every sequence of $m$ accesses $x_1, \dots, x_m$ to stored keys with [working-set numbers](working-set-number.md) $t(1), \dots, t(m)$, the total splaying cost (for each access the number of rotations, or one if there are none) satisfies

$$
\sum_{j=1}^m \mathrm{cost}(x_j) = O\left(n \log n + m + \sum_{j=1}^m \log\left(t(j) + 1\right)\right),
$$

where $t(j)$ is the number of distinct keys accessed since the previous access to $x_j$, or since the start if there is none, $x_j$ included. Explicitly, the total cost is at most

$$
9\, n \log_2 n + 5\, m + 6 \sum_{j=1}^m \log_2 t(j).
$$

Thus recently accessed keys are cheap to access again.

## Proof sketch

Use time-varying weights: before access $j$, give the key with recency rank $r$ weight $1/(r+1)^2$, total at most $2$. The ranks are $0, \dots, n-1$, in any order at the start, and each access moves its key to rank $0$ and the keys ranked before it one place back. The access lemma bounds the amortized cost of access $j$ by $O(1 + \log(r_j + 1))$, where $r_j$ is the rank of $x_j$. If $x_j$ was accessed before, $r_j + 1 = t(j)$. Otherwise only $r_j < n$ is known, but there are at most $n$ first accesses, so their logarithms add up to at most $n \log n$. The accessed key is then the root, and its new rank increases only its own weight and keeps the total weight, so it does not increase the potential. Hence the potential changes telescope up to $O(n \log n)$.

## Sources

- D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the ACM 32(3), 1985.
