# IFDS problems

An *interprocedural, finite, distributive, subset problem* (IFDS problem) is a tuple $(G^*, D, F, M, \sqcap)$, where

- $G^*$ is a [supergraph](supergraphs-and-valid-paths.md) with edge set $E^*$;
- $D$ is a finite, possibly empty set, whose elements are called dataflow facts;
- $\sqcap$ is union or intersection, called the *meet*;
- $F$ is a set of functions $2^D \to 2^D$, each of which distributes over the meet: $f(X \sqcap Y) = f(X) \sqcap f(Y)$ for all $f \in F$ and $X, Y \subseteq D$;
- $M : E^* \to F$ assigns a function of $F$ to each edge.

## Remarks

See [Meet-over-all-valid-paths solution of an IFDS problem](meet-over-all-valid-paths-solution.md) for the solution of such a problem, and [Complementary union problem of an intersection IFDS problem](complementary-union-problem.md) for the passage from intersection to union.

The source's claims beyond the statement above. The IFDS problems include the [gen/kill problems](../classical-dataflow-analyses/gen-kill-transfer-functions-are-distributive.md) such as reaching definitions, available expressions and live variables, and non-separable problems such as truly-live variables, copy-constant propagation and possibly-uninitialized variables.

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 2, Definition 2.4 (IFDS problem instances, and the restriction to union as meet with intersection handled by complementing), with the examples of IFDS problems in the abstract and the introduction.
