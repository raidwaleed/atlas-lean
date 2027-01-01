# Fixed-parameter tractability of $k$-flow decomposition

**Problem.** Let $k \ge 1$, let $G$ be a finite directed acyclic graph with source $s$ and sink $t$ and $f$ an integral $s$–$t$ flow on it (in transcript assembly, nodes are exon segments, arcs are observed splice junctions and $f$ is read coverage). A **flow decomposition** is a family of $\ell \ge 0$ $s$–$t$ paths $p_1,\dots,p_\ell$ with positive integer weights $w_1,\dots,w_\ell$ such that every arc $e$ carries $f(e)=\sum_{i:\,e\in p_i}w_i$; the paths are candidate transcripts and the weights their abundances. **$k$-Flow Decomposition** ($k$-FD) asks whether one with $\ell \le k$ exists (for the zero flow, the empty family is one); it is NP-hard.

Let every arc carry positive flow; arcs without flow are deleted first, in time linear in the number of arcs.

**Theorem.** Let $n=|V(G)|$ and let $\lambda$ be the maximum bit length of an arc flow, taking $\lambda=1$ when there are no arcs.
1. Counting an arithmetic operation on flow values as one step, $k$-FD is solvable in time $2^{O(k^2)}(n+\lambda)$, i.e. it is fixed-parameter tractable in the number $k$ of paths and linear in $n+\lambda$; the explicit bound is $4^{k^2}k^{1.5k}k^{o(k)}1.765^k\,(n+\lambda)$.
2. $k$-FD admits no polynomial kernel unless $\mathrm{NP}\subseteq\mathrm{coNP}/\mathrm{poly}$; neither do its variants with weights restricted to the source's specific weight set $U$ built from $\{1,2,4\}$ (Corollary 15, $U$-$k$-FD and $U$-$k$-FR; for other restricted sets, such as $\mathcal{W}=\{1\}$, the restricted problem is polynomial-time solvable).
3. Even with the $k$ paths prescribed, assigning integral weights to them so as to obtain a flow decomposition ($k$-Flow Weight Assignment) is NP-complete, by reduction from Exact 3-Hitting Set.

## Expansion

For each number $\ell$ of paths with $1 \le \ell \le k$, the algorithm runs a dynamic program over a topological ordering $v_1,\dots,v_n$: for each prefix $S_i$ it enumerates the routings of the $\ell$ unknown paths over the cut of arcs leaving $S_i$, of which there are at most $\sqrt{\ell}\,(0.649\ell)^\ell$ for $\ell \ge 2$ and at most one for $\ell = 1$, each extending a routing of the previous cut. The weights are not guessed: each candidate routing yields a system of linear equations "flow on arc $e$ equals the sum of the weights of the paths through $e$", and the equations collected along the scan are solved in integers $w_i\ge1$ with Lenstra-type integer programming in dimension $\ell \le k$, which is FPT in $k$ (time $O(k^{2.5k+o(k)}|L|)$). Table entries whose system has no such solution can be discarded, and the kernel lower bound comes from an AND-cross-composition of an NP-hard problem.

## Sources

- Kyle Kloster, Philipp Kuinke, Michael P. O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan and Andrew van der Poel, "A practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851 (2017), problem definitions, the routing-count lemma, the running-time theorem for the dynamic program, the NP-completeness theorem for weight assignment and the no-polynomial-kernel theorem, <https://doi.org/10.48550/arXiv.1706.07851>.
