# Cubic absorption time of the Moran process on the double star

For an integer $k \ge 1$, let $D_k$ consist of two disjoint stars, each with $k$ leaves, with an extra edge joining their centres. Write $V$ for its vertex set, so $|V|=2k+2$.

**Theorem.** Let $r>1$ be real and let $t$ be a real-valued function on the subsets of $V$ satisfying the following absorption-time equations:

- $t(\varnothing)=t(V)=0$.
- For every other mutant set $S$, give each vertex in $S$ fitness $r$ and every other vertex fitness $1$. Choose a vertex with probability proportional to its fitness and copy its mutant or resident status to a uniformly chosen neighbour. Then $t(S)$ is one plus the probability-weighted average of $t$ on the resulting mutant sets, including steps that leave $S$ unchanged.

The average of this solution over the singleton sets satisfies

$$
\frac{1}{2k+2}\sum_{v\in V} t(\{v\}) \;\ge\;
\frac{(r-1)^2}{2^5 r^4}\,(2k+2)^3 .
$$

## Remarks

In particular the Moran process itself satisfies the bound. Let the Moran process (reproducer chosen proportional to fitness, offspring placed on a uniformly random neighbour) on $D_k$ start from a single mutant of fitness $r$ at a uniformly random vertex. Then the expected absorption time (time to fixation or extinction) is at least

$$
\frac{(r-1)^2}{2^5 r^4}\,|V|^3 .
$$

The expected absorption times from all mutant sets are finite, because $D_k$ is finite and connected, and they satisfy the equations above.

The idea behind the bound is as follows. The initial mutant lies on a leaf of one star with probability $k/(k+1) \ge 1/2$, and a mutant on a leaf (degree $1$) goes extinct with probability at most $1/r$. Write $x_1$ for the centre of this star and $x_2$ for the centre of the other. The process cannot fixate before a leaf of the other star becomes a mutant, and while the mutants occupy only the first star, each step starts a successful invasion of the second star with probability at most $r^2/(2(k+1)^3)$, of order $1/n^3$ rather than $1/n^2$ with $n=|V|$: the centre $x_1$ must spawn a mutant onto $x_2$ (probability at most $r/(2(k+1)^2)$), and $x_2$ must then spawn before any leaf of the second star does (probability less than $r/(k+1)$). So fixation before time $C(k+1)^3$, $C = (r-1)/r^3$, has probability at most $(r-1)/(2r)$, and the expected absorption time from such a start is at least $C(k+1)^3(1 - 1/r - (r-1)/(2r)) = \frac{(r-1)^2}{2r^4}(k+1)^3$, which gives the bound since $|V| = 2(k+1)$. The bound shows that the general upper bound $n^{3+o(1)}$ on the expected absorption time on connected undirected graphs (same paper, Theorem 1) cannot be improved beyond the $o(1)$ in the exponent.

## Sources

- Leslie Ann Goldberg, John Lapinskas and David Richerby, *Phase Transitions of the Moran Process and Algorithmic Consequences*, [arXiv:1804.02293v4](https://arxiv.org/abs/1804.02293v4), §5, Theorem 44, pp. 29–30 (bound for the expected absorption time; the conditional form for solutions of the equations is derived here).
