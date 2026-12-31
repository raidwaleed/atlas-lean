# Size and independence of the ER-SpUD output under a rank bound

Let $p,n$ be nonnegative integers and let $S\subseteq\mathbb R^p$ be finite. Suppose that

$$
\dim_{\mathbb R}\operatorname{span}_{\mathbb R}(S)\ge n.
$$

For any strict total order on $S$ to break ties, the
[greedy selection of independent ER-SpUD candidates](er-spud-greedy-row-selection.md) with target
$n$ returns a list of length $n$ with no repetitions, and the set of its entries is linearly
independent over $\mathbb R$. This includes $n=0$, with empty output.

## Proof sketch

Each append adds a vector outside the current span, preserving independence and introducing no
repetition. The length cannot exceed $n$. While it is below $n$, every candidate already
examined lies in the current span: a skipped candidate was in the span when examined, and the
span can only grow. If the list were still short at the end, fewer than $n$ vectors would span
all of $S$, contrary to the dimension bound.

## Sources

- D. A. Spielman, H. Wang, and J. Wright, *Exact Recovery of Sparsely-Used Dictionaries*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, Section 5.2, algorithm Greedy, steps 1–2, p. 37.7.
