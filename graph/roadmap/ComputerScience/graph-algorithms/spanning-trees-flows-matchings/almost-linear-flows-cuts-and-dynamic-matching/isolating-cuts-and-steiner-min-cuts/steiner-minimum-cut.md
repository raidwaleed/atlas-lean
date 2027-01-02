# Steiner minimum cuts of a terminal set

Let $G = (V, E, w)$ be a finite undirected graph (connected in the usual setting, though connectivity is not needed here) with positive real edge weights, without loops and with parallel edges merged into one edge of their total weight, and let $R \subseteq V$ be a set of terminals with $|R| \ge 2$. For $S \subseteq V$ let $\partial S$ be the set of edges with exactly one endpoint in $S$, and let $w(\partial S)$ be their total weight. A set $S \subseteq V$ is an *$R$-Steiner cut* if $S \cap R \ne \emptyset$ and $R \not\subseteq S$, that is, the edges $\partial S$ separate some terminal $s \in S$ from some terminal $t \notin S$. The *Steiner minimum cut value* is

$$
\lambda_R(G) = \min \{\, w(\partial S) : S \subseteq V,\ \emptyset \ne S \cap R \ne R \,\}.
$$

For $R = \{s, t\}$ this is the minimum $s$-$t$ cut value $\lambda_G(s,t)$, and for $R = V$ it is the global edge connectivity $\lambda(G)$, the weight of a global minimum cut. A global minimum cut $S$ is *trivial* if $|S| = 1$ or $|V \setminus S| = 1$.

## Sources

- Jason Li, Debmalya Panigrahi, "Deterministic Min-cut in Poly-logarithmic Max-flows", FOCS (2020), arXiv:2111.02008.
- Matthew Ding, Jason Li, "Deterministic Minimum Steiner Cut in Maximum Flow Time", ESA (2024), LIPIcs, doi:10.4230/LIPIcs.ESA.2024.46, arXiv:2312.16415.
