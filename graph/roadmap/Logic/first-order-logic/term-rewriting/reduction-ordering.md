# Reduction ordering

Let $T_\Sigma(X)$ be the set of [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) over a signature $\Sigma$ and a set $X$ of variables. A *reduction ordering* on $T_\Sigma(X)$ is a [rewrite ordering](rewrite-ordering.md) $\sqsupset$ on $T_\Sigma(X)$ that is well-founded: there is no infinite chain $t_0 \sqsupset t_1 \sqsupset t_2 \sqsupset \cdots$ of terms.

Written out, $\sqsupset$ is irreflexive and transitive, it has no infinite chain as above, and it has the following two properties.

- $s \sqsupset s'$ implies $f(t_1, \dots, s, \dots, t_n) \sqsupset f(t_1, \dots, s', \dots, t_n)$, with $s$ and $s'$ at the same argument place, for all function symbols $f$ and terms $s, s', t_i$.
- $s \sqsupset s'$ implies $s\sigma \sqsupset s'\sigma$ for all terms $s, s'$ and every substitution $\sigma : X \to T_\Sigma(X)$.

See [Rewrite relation on terms](rewrite-relation-on-terms.md) for the last two conditions, [Compatibility with operations and replacement at a position](compatibility-and-replacement-at-a-position.md) for the first of them at an arbitrary position of a term, and [The one-step relation of a term rewriting system is a rewrite relation](one-step-relation-is-a-rewrite-relation.md) for the relations that come from rewrite rules.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 4.5, pp. 114–115: reduction orderings.
