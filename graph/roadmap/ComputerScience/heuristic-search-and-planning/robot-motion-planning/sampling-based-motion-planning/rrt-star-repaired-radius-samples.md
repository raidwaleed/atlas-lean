# Independent uniform samples for point-goal RRT*

Consider a point-goal problem in Euclidean dimension $d\ge 2$, with start and target in a
Borel free set $F\subseteq[0,1]^d$ of positive Lebesgue measure, steering limit $\eta>0$
and radius coefficient $\gamma\ge 0$. Write $\lambda$ for Lebesgue measure on $\mathbb R^d$.
The sampling law for $(q_i)_{i\ge 0}$ is the product of copies of the
[uniform free-set law](../robust-feasibility/free-law.md) on the stream space $(\mathbb R^d)^{\mathbb N}$:

$$
\nu^{\otimes\mathbb N},\qquad
\nu(B)=\frac{\lambda(B\cap F)}{\lambda(F)}
\quad\text{for Borel sets }B\subseteq\mathbb R^d.
$$

Thus the samples are independent, each with the uniform law on $F$.

See [Point-goal RRT* with the repaired radius](rrt-star-repaired-radius-tree.md) for the run on a given stream.

## Sources

- K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020, §II.A, Definition 1 and §II.B, Algorithm 2 (setting and sampling).
