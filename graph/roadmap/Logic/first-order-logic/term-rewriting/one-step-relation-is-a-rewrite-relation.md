# The one-step relation of a term rewriting system is a rewrite relation

Let $R$ be a [term rewriting system](../automated-deduction/term-rewriting-systems.md) over a signature $\Sigma$ and a set $X$ of variables: a set of rules $l \to r$ between terms of $T_\Sigma(X)$ such that $l$ is not a variable and every variable of $r$ occurs in $l$. Its one-step relation $\to_R$ is the least binary relation on $T_\Sigma(X)$ that contains $l\sigma \to_R r\sigma$ for every rule $l \to r$ of $R$ and every substitution $\sigma$ and that is compatible with $\Sigma$-operations.

**Lemma.** The relation $\to_R$ is a [rewrite relation](rewrite-relation-on-terms.md) on $T_\Sigma(X)$: it is compatible with $\Sigma$-operations, and $s \to_R t$ implies $s\sigma \to_R t\sigma$ for every substitution $\sigma$.

See [Compatibility with operations and replacement at a position](compatibility-and-replacement-at-a-position.md) for closure under replacement at an arbitrary position of a term.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 4.5, pp. 114–115: rewrite relations.
