# Kolaitis-Panttaja-Tan: complexity of the existence-of-solutions problem in data exchange

Existence of solutions in data exchange is polynomial for a fixed mapping with weakly acyclic target tgds, but both assumptions are needed: some fixed mapping with non-weakly-acyclic target constraints is undecidable, and with the mapping as input the problem is EXPTIME-complete for full tgds and 2EXPTIME-complete for weakly acyclic target tgds.

**Theorem (after Kolaitis, Panttaja and Tan, 2006).** A *schema mapping* consists of a finite set of source-to-target tgds and a finite set of target dependencies (tgds and egds). The *existence-of-solutions problem* asks, given a finite ground source instance $I$, whether there is a finite target instance $J$ such that $(I, J)$ satisfies all dependencies; an egd that would equate two distinct constants rules out a solution. In the *data* version the mapping is fixed; in the *combined* version the mapping (written out explicitly) is part of the input.

1. There is a fixed schema mapping, given by st-tgds and target tgds and egds, for which the data version of the existence-of-solutions problem is undecidable; its target tgds are not weakly acyclic.
2. The combined version is $\mathsf{EXPTIME}$-complete when restricted to schema mappings whose tgds are all full (no existential quantifiers). For schema mappings whose target tgds form a weakly acyclic set it is $2\mathsf{EXPTIME}$-complete, and in $\mathsf{EXPTIME}$ if in addition the number of special edges on a path of the dependency graph is bounded by a constant.

In contrast (Fagin, Kolaitis, Miller and Popa), for each fixed mapping with weakly acyclic target tgds the data version is solvable in polynomial time by the chase, which is the base result that both items show cannot be extended.

## Expansion

For item 1 the paper uses universal algebra: target constraints that fail weak acyclicity can force a solution to contain a finite algebra satisfying identities determined by the source instance, and an undecidable problem about finite algebras is reduced to the existence of solutions for one fixed mapping. For item 2, there is a solution exactly when the chase does not equate two constants. With full tgds the chase creates no new values, so it has at most exponentially many facts; hardness is by reduction from the evaluation of Datalog programs with a single rule and a ground fact for its head predicate $A$, from which the recursion starts. Full source-to-target tgds copy the input database and this fact, the rule becomes a full target tgd, and an egd equates two distinct constants if the requested fact $A(c_1, \dots, c_k)$ is derived: the source also contains $W(c_1, \dots, c_k, d)$ with a new constant $d$, and the egd is $A(x_1, \dots, x_k) \wedge W(x_1, \dots, x_k, y) \to x_1 = y$. So there is a solution exactly when the fact is not derivable, and since $\mathsf{EXPTIME}$ is closed under complement, the combined problem is $\mathsf{EXPTIME}$-hard. For weakly acyclic sets the chase still terminates, but the polynomial that bounds it for a fixed mapping depends on the mapping, and its degree can be exponential: for $R_i(x) \wedge R_i(y) \to \exists z\,(E_i(x, y, z) \wedge R_{i+1}(z))$, $i < n$, two elements in $R_0$ lead to $2^{2^i}$ elements in $R_i$. So the chase gives doubly exponential time in general, and exponential time if the number of special edges on a path is bounded. (The source states the exponential bound for all weakly acyclic sets, with reference to the bound on the chase; the example shows that this bound does not give it, and the lower bound that follows excludes it, because $\mathsf{EXPTIME} \ne 2\mathsf{EXPTIME}$.) The doubly exponential lower bound comes from query answering, which is $2\mathsf{EXPTIME}$-complete under weakly acyclic sets of tgds: a Boolean conjunctive query $q$ is entailed exactly when there is no solution after adding a fact $T(c, d)$ with $c \ne d$ and the egd $q \wedge T(x, x') \to x = x'$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weak acyclicity and the polynomially bounded chase for a fixed mapping.
- The universal-algebra encoding used for undecidability.
- The bounds on the chase when the mapping is part of the input, and the lower bounds for Datalog evaluation and for query answering under weakly acyclic sets.

## Depends on

- [Weakly acyclic dependencies have polynomially bounded chase](../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Weakly acyclic dependencies have polynomially bounded chase](../dependencies-and-the-chase/weakly-acyclic-dependencies-have-polynomially-bounded-chase.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- P. G. Kolaitis, J. Panttaja and W.-C. Tan, "The complexity of data exchange", Proceedings of the 25th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2006), pp. 30–39, [doi:10.1145/1142351.1142357](https://doi.org/10.1145/1142351.1142357) (undecidability under a minimal relaxation of weak acyclicity; Theorems 4.2 and 4.5 and Table 2 for the combined problem).
- G. Gottlob, M. Manna and C. Marte, "Dyadic existential rules", Theory and Practice of Logic Programming 24(2) (2024), pp. 227–249, [doi:10.1017/S1471068423000327](https://doi.org/10.1017/S1471068423000327) (table of complexities, with 2EXPTIME-completeness of query answering under weakly acyclic sets in combined complexity).
