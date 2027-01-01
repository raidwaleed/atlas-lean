# Point-goal RRT* with the repaired radius

Fix an integer $d\ge 2$, a Borel free set $F\subseteq [0,1]^d$ of positive Lebesgue measure,
a start $s\in F$, a target $t\in F$, a steering limit $\eta>0$ and a coefficient $\gamma\ge 0$.
Use Euclidean distance. Given any sequence $q_0,q_1,\ldots$ in $\mathbb R^d$ and an integer $n\ge 0$,
a state $T$ is called an output of the run when there is a sequence of states $(T_i)_{i\ge 0}$
with the specified initial state, $T_n=T$, and each $T_{i+1}$ obtained from $T_i$ by the
following update with sample $q_i$ for $0\le i < n$.

A state records a nonnegative integer vertex count $m$ and two tables indexed by nonnegative
integers: positions $p_v\in\mathbb R^d$ and nonnegative integer parent indices $a_v$. The vertices have indices $0,\ldots,m-1$, with $0$ the root in a run. Initially $m=1$, with
$p_v=s$ and $a_v=0$ at every index. To compute $C(v)$, start at $v$ and follow parent indices
until reaching $0$ or taking $m$ steps, whichever comes first. Sum the lengths of successive
segments in the reversed list of positions, with sum zero for a single position.
For the count $m\ge 1$ before an insertion use the radii

$$
r(m)=\gamma\left(\frac{\log m}{m}\right)^{1/(d+1)},\qquad
\rho_m=\min\{\eta,r(m)\},
$$

where $\log$ is natural.

1. Choose a vertex $u$ nearest to $q_i$, allowing any tie choice. Put $w=q_i$ if
   $\lVert q_i-p_u\rVert\le\eta$, and otherwise put
   $w=p_u+(\eta/\lVert q_i-p_u\rVert)(q_i-p_u)$. If the closed segment $[p_u,w]$ is not contained
   in $F$, keep the state unchanged and end this iteration.
2. Take $A$ to consist of the old vertices $v$ satisfying both $\rho_m>0$ and
   $\lVert p_v-w\rVert\le\rho_m$. Start with candidate $c=u$, even if $u\notin A$.
   Visit each member $v$ of $A$ once, in any order. Replace $c$ by $v$ if $[p_v,w]\subseteq F$ and
   $C(v)+\lVert p_v-w\rVert < C(c)+\lVert p_c-w\rVert$; otherwise keep $c$.
3. Insert index $m$ with position $w$ and parent $c$, even if the position already occurs.
   The count is now $m+1$, so each cost computation may follow up to $m+1$ parent links.
   Visit each member $v$ of the same $A$ once more, in any order, using the current state at
   each visit. Set $a_v=m$ if $[w,p_v]\subseteq F$ and $C(m)+\lVert w-p_v\rVert < C(v)$;
   otherwise keep its parent. Leave all table entries not specified by the updates unchanged.

See [Independent uniform samples for point-goal RRT*](rrt-star-repaired-radius-samples.md) for the sampling law.

## Remarks

The output after $n$ iterations is the rooted tree: its root is $0$, and each other vertex $v$ has
the parent $a_v$. At every stage of a run, $C(v)$ is the sum of edge lengths on the current tree
path from $s$ to $v$, for each vertex $v$.

At $n=0$ the output is the initial state. At $m=1$ or $\gamma=0$ the radius is zero, so the
neighbour set is empty even at a coincident position. The update does not test for arrival at
the target. These observations are not part of the definition.

## Sources

- K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020, [accepted manuscript](https://par.nsf.gov/servlets/purl/10192531), §II.A, Definition 1 (setting and length), §II.B, Algorithm 2 and Remark 1 (tree and steering), §IV, equation (2) (radius) and §IV.A, proof of Lemma 1 (steering within reach).
