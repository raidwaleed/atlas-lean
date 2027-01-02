# Wilber's funnel bound

Let $n,m$ be natural numbers and $X=(x_t)_{0\le t < m}$ a sequence of keys from $\{i\in\mathbb{N}:i < n\}$, with repetitions allowed. The *funnel bound* counts changes of side in the following lists, one for each access.

At time $0\le t < m$, consider each key $a\ne x_t$ that occurs before $t$. Let $s$ be the last time before $t$ with $x_s=a$. Keep $a$ in the *funnel* exactly when there is no index $j$ with $s < j < t$ satisfying

$$
\min(a,x_t)\le x_j\le\max(a,x_t).
$$

Order the retained keys by increasing $s$. Label each key left if it is smaller than $x_t$ and right if it is larger. Let $\kappa_t(X)$ count adjacent pairs of different labels, with count zero for an empty list or a singleton. The funnel bound is the natural number

$$
\mathrm{W2}(X)=\sum_{0\le t < m}\kappa_t(X).
$$

In particular, the empty sequence has sum zero; it is the only sequence when $n=0$.

## Remarks

The [comparison with block counts](funnel-block-count-comparison.md) and the geometric description below are not part of the definition.

The geometric description of a funnel is separate from this comparison. Fix an access at time $t$ and a key $a\ne x_t$ accessed earlier, and let $s$ be the last time before $t$ when $a$ was accessed. The key $a$ belongs to the funnel at $t$ exactly when the closed rectangle whose opposite corners are the points corresponding to the accesses at $s$ and $t$ contains no other point of the [access point set](../geometric-view-of-bst-access/access-point-set.md).

## Sources

- Robert Wilber, "Lower Bounds for Accessing Binary Search Trees with Rotations", SIAM Journal on Computing 18(1) (1989); FOCS (1986).
- Victor Lecomte, Omri Weinstein, "Settling the Relationship Between Wilber's Bounds for Dynamic Optimality", ESA (2020), arXiv:1912.02858.
