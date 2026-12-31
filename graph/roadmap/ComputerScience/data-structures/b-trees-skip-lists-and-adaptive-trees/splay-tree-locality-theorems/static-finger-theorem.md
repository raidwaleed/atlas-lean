# Static finger theorem for splay trees

For every splay tree on a key set $s$ with $|s| = n$, every finger $f \in s$, and every sequence of $m$ accesses $x_1, \dots, x_m$ to keys of $s$, the total splaying cost (for each access the number of rotations, or one if there are none) satisfies

$$
\sum_{j=1}^m \mathrm{cost}(x_j) = O\left(n \log n + m + \sum_{j=1}^m \log\left(d(f, x_j) + 1\right)\right),
$$

where $d(f, y)$ is the [finger distance](finger-dist.md): $0$ if $y = f$, and otherwise one plus the number of keys of $s$ strictly between $f$ and $y$. Explicitly, the total cost is at most

$$
(2 + \log_2 3)\, n \log_2 n + (4 \log_2 3 + 1)\, m + 6 \sum_{j=1}^m \log_2\left(d(f, x_j) + 1\right).
$$

## Proof sketch

Apply the weighted access lemma with weights $w(y) = 1/(d(f,y) + 1)^2$. The total weight $W$ is at most $3$, since the distances on each side of the finger are distinct and $\sum_{k \ge 1} 1/k^2 \le 2$. The amortized cost of accessing $y$ is then $O(1 + \log(W / w(y))) = O(1 + \log(d(f,y) + 1))$, and the initial potential exceeds the final one by $O(n \log n)$.

## Sources

- D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the ACM 32(3), 1985.
