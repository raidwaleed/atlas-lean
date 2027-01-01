# Relation on terms stable under substitutions

Let $T_\Sigma(X)$ be the set of [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) over a signature $\Sigma$ and a set $X$ of variables. A *substitution* is a map $\sigma : X \to T_\Sigma(X)$, and $s\sigma$ is the term obtained from $s$ by replacing every occurrence of each variable $x$ by $\sigma(x)$, all at the same time. A binary relation $\sqsupset$ on $T_\Sigma(X)$ is called *stable under substitutions* when $s \sqsupset s'$ implies $s\sigma \sqsupset s'\sigma$ for all terms $s, s'$ and every substitution $\sigma$.

See [Rewrite relation on terms](rewrite-relation-on-terms.md) for the relations that are also compatible with the operations of $\Sigma$.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 4.5, pp. 114–115: stability under substitutions.
