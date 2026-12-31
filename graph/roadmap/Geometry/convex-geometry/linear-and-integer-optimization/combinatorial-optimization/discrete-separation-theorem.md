# Discrete separation of supermodular and submodular set functions

Let $E$ be a finite set, and let $f$ and $g$ be real-valued functions on the set of all subsets of $E$ with $f(\emptyset) = g(\emptyset) = 0$ such that, for all $S, T \subseteq E$,

$$
f(S \cup T) + f(S \cap T) \le f(S) + f(T), \qquad g(S \cup T) + g(S \cap T) \ge g(S) + g(T),
$$

that is, $f$ is submodular and $g$ is supermodular. Suppose that $g(S) \le f(S)$ for all $S \subseteq E$.

Then there is a vector $h \in \mathbb{R}^E$ with

$$
g(S) \le \sum_{e \in S} h_e \le f(S) \quad \text{for all } S \subseteq E.
$$

If moreover all values of $f$ and $g$ are integers, then $h$ can be chosen in $\mathbb{Z}^E$.

## Expansion

The proof is by induction on the number of elements of $E$; for $E = \emptyset$ there is nothing to show. Let $e \in E$ and let $X, Y$ be subsets of $E \setminus \{e\}$. The two inequalities for $f$ and $g$ give

$$
g(X \cup \{e\}) + g(Y) \le g(X \cup Y \cup \{e\}) + g(X \cap Y) \le f(X \cup Y \cup \{e\}) + f(X \cap Y) \le f(X) + f(Y \cup \{e\}).
$$

So there is a number $t$ with $g(X \cup \{e\}) - f(X) \le t \le f(Y \cup \{e\}) - g(Y)$ for all such $X$ and $Y$, and $t$ can be an integer if $f$ and $g$ have integer values. Put $h_e = t$. On the subsets $X$ of $E \setminus \{e\}$ the function $\min(f(X), f(X \cup \{e\}) - t)$ is submodular, the function $\max(g(X), g(X \cup \{e\}) - t)$ is supermodular, the second is at most the first, and both are $0$ at $\emptyset$. By induction there is a vector for these two functions, and with $h_e = t$ it gives $h$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Frank's article and in Fujishige's book for the discrete separation theorem, compare the statement with them and give the places.

## Depends on

- [Submodular set function](../../../../ComputerScience/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)
- [Supermodular set function on the subsets of a set](../../../../ComputerScience/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/is-supermodular-on.md)
- [Diminishing marginal returns characterize submodularity](../../../../ComputerScience/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/diminishing-marginal-returns.md), for the form of submodularity that is used here

## Proof depends on

None.

## Related topics

- [Edmonds' polymatroid intersection theorem](../../../../Combinatorics/matroid-theory/matroid-polytopes-and-polymatroids/edmonds-polymatroid-intersection-theorem.md)

## Sources

- A. Frank, "An algorithm for submodular functions on graphs", *Annals of Discrete Mathematics* 16 (1982), 97–120 (not read; unverified).
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005 (not read; unverified).
