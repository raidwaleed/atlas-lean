# Dynamic partial sums over a group

Let $n$ be a natural number and $(G, +)$ a finite group, not necessarily abelian, whose elements are encoded in $\delta = \lceil \log_2 |G| \rceil$ bits. The *dynamic partial sums problem* over $G$ maintains an array $A[1..n] \in G^n$, initially all zero, under $\mathrm{update}(i, g)$, which sets $A[i] \leftarrow g$ and leaves the other entries unchanged, and $\mathrm{sum}(i)$, which returns $A[1] + A[2] + \dots + A[i]$ in this order, for $1 \le i \le n$ and $g \in G$.

## Sources

- Mihai Pătraşcu, Erik D. Demaine, "Logarithmic Lower Bounds in the Cell-Probe Model", SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041.
- Michael L. Fredman, Michael E. Saks, "The Cell Probe Complexity of Dynamic Data Structures", STOC (1989).

## Related topics

- [The cell-probe model](../../range-query-and-spatial-structures/advanced-data-structures/the-cell-probe-model.md)
