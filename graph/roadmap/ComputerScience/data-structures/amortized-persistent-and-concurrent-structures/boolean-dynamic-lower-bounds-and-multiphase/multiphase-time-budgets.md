# Time budgets of the multiphase problem

Let $I$ be a set of indices with a filter $L$ on it, for example the natural numbers with $j \to \infty$. For each $j \in I$ let $n_j$ and $k_j$ be natural numbers, the length and the number of the strings that are preprocessed in the [multiphase problem](multiphase-problem.md), and let $\tau_j$, $T_1(j)$, $T_2(j)$, $T_3(j)$ be nonnegative real numbers, a parameter and the times of Phases I, II and III.

The three phases are said to have the time budgets $O(nk\tau)$, $O(n\tau)$ and $O(\tau)$ when, along $L$,

$$
T_1(j) = O(n_j k_j \tau_j), \qquad T_2(j) = O(n_j \tau_j), \qquad T_3(j) = O(\tau_j).
$$

The same $\tau$ appears in all three bounds. Here $a(j) = O(b(j))$ along $L$, for nonnegative $a$ and $b$, means that there is a constant $C$ such that the set of all $j$ with $a(j) \le C\, b(j)$ belongs to $L$; when $j \to \infty$ in the natural numbers, this says that $a(j) \le C\, b(j)$ for all sufficiently large $j$.

## Remarks

These are the budgets of Pătraşcu's original normalization of the problem. This is not part of the definition.

## Sources

- Mihai Pătraşcu, "Towards Polynomial Lower Bounds for Dynamic Problems", STOC (2010).
