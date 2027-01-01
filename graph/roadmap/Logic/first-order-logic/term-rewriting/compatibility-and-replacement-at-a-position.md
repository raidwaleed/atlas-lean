# Compatibility with operations and replacement at a position

Let $T_\Sigma(X)$ be the set of [terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md) over a signature $\Sigma$ and a set $X$ of variables. A *position* of a term $t$ is either the root position $\varepsilon$ or, when $t = f(t_1, \dots, t_n)$, a pair $i\,q$ of an index $1 \le i \le n$ and a position $q$ of $t_i$. The subterm $t|_p$ is given by $t|_\varepsilon = t$ and $f(t_1, \dots, t_n)|_{i\,q} = t_i|_q$. The term $t[s]_p$, obtained from $t$ by replacing its subterm at the position $p$ by the term $s$, is defined by $t[s]_\varepsilon = s$ and

$$
f(t_1, \dots, t_n)[s]_{i\,q} = f(t_1, \dots, t_{i-1}, t_i[s]_q, t_{i+1}, \dots, t_n).
$$

**Lemma.** For every binary relation $\sqsupset$ on $T_\Sigma(X)$ the following two conditions are equivalent.

1. The relation $\sqsupset$ is *compatible with $\Sigma$-operations*: $s \sqsupset s'$ implies $f(t_1, \dots, s, \dots, t_n) \sqsupset f(t_1, \dots, s', \dots, t_n)$, with $s$ and $s'$ at the same argument place, for all function symbols $f$ and terms $s, s', t_i$.
2. For all terms $s, s'$, every term $t$ and every position $p$ of $t$, $s \sqsupset s'$ implies $t[s]_p \sqsupset t[s']_p$.

See [Context Closed](../automated-deduction/context-closed.md) for condition 1, and [Rewrite relation on terms](rewrite-relation-on-terms.md) for the relations that satisfy it and are stable under substitutions.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 4.5, pp. 114–115: compatibility with $\Sigma$-operations and Lemma 4.18.
