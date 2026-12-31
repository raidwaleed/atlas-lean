# All types in one neutral Moran process

Let $V$ be a set of $N\ge1$ vertices and let $W=(w_{ij})_{i,j\in V}$ be a real matrix with nonnegative entries and all row sums equal to $1$. Let $(i_1,j_1),(i_2,j_2),\dots$ be independent pairs of vertices with $\Pr[(i_t,j_t)=(i,j)]=w_{ij}/N$. Let $A_0$ be the identity map of $V$, and for $t\ge1$ let $A_t:V\to V$ agree with $A_{t-1}$ except at $j_t$, where $A_t(j_t)=A_{t-1}(i_t)$. So $A_t(v)$ is the vertex at time $0$ from which the individual at $v$ at time $t$ descends.

1. For every set $S\subseteq V$ the sets $S_t=\{v\in V:A_t(v)\in S\}$, $t\ge0$, are a run of the [Moran process](fixation-probabilities-on-a-graph-with-a-global-source.md) on $W$ with mutant fitness $r=1$, started from $S$: they have its law.
2. The images $A_t(V)$ form a decreasing sequence of nonempty sets.
3. $S_t=V$ if and only if $A_t(V)\subseteq S$, and $S_t=\emptyset$ if and only if $A_t(V)\cap S=\emptyset$.

## Depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md), for the Moran process on $W$
- [Replace](replace.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
