# Greedy submodular maximization over matroids and p-systems

Let $E$ be finite, $f : 2^E \to \mathbb{R}_{\ge 0}$ monotone and submodular, and $\mathcal{I}$ a $p$-system on $E$ for a natural number $p$. The **greedy algorithm**, starting from $\emptyset$ and repeatedly adding a feasible element of maximum marginal gain until no feasible element remains, returns a maximal independent set $G$ with

$$
f(G) \ge \frac{1}{p + 1}\, f(O)
$$

for every $O \in \mathcal{I}$. For a single matroid this is the factor $1/2$, and it is tight for the greedy algorithm already for a matroid on three elements.

## Proof sketch

Let $G_i$ be the first $i$ greedy choices as a set, with $G_0=\emptyset$ and $G_m=G$. For each $e\in O\setminus G$, let $b(e)$ be the first $i$ for which $G_i\cup\{e\}$ is infeasible. This index exists by maximality of $G$, and $b(e)\ge 1$ by heredity. Put $B_i=\{e\in O\setminus G:b(e)\le i\}$. The set $G_i$ is maximal independent in $G_i\cup B_i$, while $B_i$ is independent and can be extended to a maximal independent subset there. Thus $|B_i|\le p i$.

Process the elements of $O\setminus G$ in nondecreasing order of $b(e)$. Assign each to a slot in one of the first $b(e)$ steps, allowing $p$ slots per step. The bound on $|B_{b(e)}|$ ensures a free slot. If $e$ is assigned to step $j$, it was feasible just before that step. By submodularity and the greedy choice, its marginal gain when appended to $G$ and previously appended elements is at most $f(G_j)-f(G_{j-1})$. Summing gives

$$
f(O)\le f(G\cup O)\le f(G)+p\bigl(f(G)-f(\emptyset)\bigr)\le (p+1)f(G).
$$

For tightness, take the partition matroid on $\{a,b,c\}$ allowing at most one element from each of $\{a,b\}$ and $\{c\}$. Let $f$ count the distinct colours selected, with $a,c$ red and $b$ blue. Greedy may pick $a$ first and then $c$, scoring one, while $\{b,c\}$ scores two.

## Depends on

- [p-systems](p-systems.md)
- [Submodular set function](../../approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Proof depends on

- [Intersections of k matroids are k-systems](matroid-intersections-are-k-systems.md)

## Sources

- M. L. Fisher, G. L. Nemhauser and L. A. Wolsey, *An Analysis of Approximations for Maximizing Submodular Set Functions II*, Mathematical Programming Study 8, 1978.
- G. Călinescu, C. Chekuri, M. Pál and J. Vondrák, *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, SIAM Journal on Computing 40(6), 2011.
