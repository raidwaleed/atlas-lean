# The residual top program at a bottom interpretation

Let $P$ be a [finite ground normal program](normal-logic-program.md), let $U$ be a [splitting set](splitting-set-of-a-ground-normal-program.md) of $P$, and let $X\subseteq U$. For a rule $r$ write $h(r)$ for its head, $r^+$ for its positive body and $r^-$ for its negative body. The *residual top program* of $P$ at $X$ is the finite ground normal program obtained from $P$ in two steps.

- Keep exactly the rules $r$ of $P$ with $h(r)\notin U$, $r^+\cap U\subseteq X$ and $r^-\cap U\cap X=\varnothing$.
- Replace each rule $r$ that is kept by the rule with head $h(r)$, positive body $r^+\setminus U$ and negative body $r^-\setminus U$.

In particular, no rule of the residual top program has its head or an atom of its positive or negative body in $U$.

The same two steps define a program for arbitrary sets $U$ and $X$ of atoms.

See [Splitting set theorem](splitting-set-theorem.md).

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.4 (splitting sets, the base $b_U$ and the partial evaluation $e_U$ for programs with negation as failure) and Proposition 3.10 (the splitting theorem for answer sets; for programs without classical negation every set of atoms is consistent, and answer sets are the stable models of Gelfond and Lifschitz, as the bibliographical notes say); the bibliographical notes credit the splitting discussion to Lifschitz and Turner (1994).
- V. Lifschitz and H. Turner, "Splitting a logic program", in *Logic Programming: Proceedings of the Eleventh International Conference (ICLP 1994)*, MIT Press, 1994, author copy <https://www.cs.utexas.edu/~ai-lab/pubs/splitting.pdf>, Section 3: splitting sets, bottom, $e_U$ and solutions, and the Splitting Set Theorem (p. 5), for disjunctive programs with classical negation.
