# Rewrite relation on terms

Let $T_\Sigma(X)$ be the set of [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) over a signature $\Sigma$ and a set $X$ of variables. A *substitution* is a map $\sigma : X \to T_\Sigma(X)$, and $s\sigma$ is the term obtained from $s$ by replacing every occurrence of each variable $x$ by $\sigma(x)$, all at the same time. A binary relation $\sqsupset$ on $T_\Sigma(X)$ is called a *rewrite relation* when it has the following two properties.

- It is *compatible with $\Sigma$-operations*: $s \sqsupset s'$ implies $f(t_1, \dots, s, \dots, t_n) \sqsupset f(t_1, \dots, s', \dots, t_n)$, with $s$ and $s'$ at the same argument place, for all function symbols $f$ and terms $s, s', t_i$.
- It is *stable under substitutions*: $s \sqsupset s'$ implies $s\sigma \sqsupset s'\sigma$ for all terms $s, s'$ and every substitution $\sigma$.

See [Context Closed](../automated-deduction/context-closed.md) for the first property, [Relation on terms stable under substitutions](relation-stable-under-substitutions.md) for the second, and [Rewrite ordering](rewrite-ordering.md) for the rewrite relations that are strict partial orderings.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 4.5, pp. 114–115: compatibility with $\Sigma$-operations, stability under substitutions and rewrite relations.
