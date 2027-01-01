# Complementary union problem of an intersection IFDS problem

Let $(G^*, D, F, M, \cap)$ be an [IFDS problem](ifds-problems-and-the-meet-over-all-valid-paths.md) whose meet is intersection. For $f : 2^D \to 2^D$ let

$$f^c(X) = D \setminus f(D \setminus X) \qquad (X \subseteq D).$$

Let $F^c = \{f^c \mid f \in F\}$, and let $M^c(e) = M(e)^c$ for each edge $e$ of $G^*$. By De Morgan's laws each $f^c$ with $f \in F$ distributes over union, so $(G^*, D, F^c, M^c, \cup)$ is an IFDS problem whose meet is union.

Write $\mathrm{MVP}_n$ and $\mathrm{MVP}^c_n$ for the [meet-over-all-valid-paths solutions](meet-over-all-valid-paths-solution.md) of the first and of the second problem at a node $n$. Then, for every node $n$ of $G^*$,

$$\mathrm{MVP}^c_n = D \setminus \mathrm{MVP}_n.$$

## Remarks

The source's claims beyond the statement above. A problem with intersection as meet is handled by dualizing it to the complementary union problem: a must-be-$X$ problem becomes a may-not-be-$X$ problem.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 2, Definition 2.4 (the restriction to union as meet with intersection handled by complementing).
