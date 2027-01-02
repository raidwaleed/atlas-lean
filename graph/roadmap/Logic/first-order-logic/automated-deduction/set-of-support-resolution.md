# The set-of-support strategy for first-order resolution

Work in a first-order language without equality. Here a *clause* is a finite set of literals, read as the universal closure of the disjunction of its members, in structures with a nonempty domain, and the empty clause $\square$ is false. A *resolvent* of two clauses $C$ and $D$ is a clause

$$(C'\sigma \setminus K\sigma) \cup (D'\sigma \setminus M\sigma),$$

where $C'$ and $D'$ are variants of $C$ and $D$ without a common variable, $K \subseteq C'$ and $M \subseteq D'$ are nonempty, all literals in $K$ have the same sign and all literals in $M$ the opposite one, and $\sigma$ is a [most general unifier](../first-order-unification/is-mgu.md) of the atoms of all literals in $K \cup M$.

Let $S$ and $T$ be sets of clauses, finite or infinite, such that $S$ is satisfiable. Put $T_0 = T$, and for $i \ge 0$ let $T_{i+1}$ be the union of $T_i$ and the set of all resolvents of a clause in $T_i$ and a clause in $S \cup T_i$. So two clauses that both belong to $S$ and not to $T_i$ are never resolved with each other at step $i$.

Then $S \cup T$ is unsatisfiable if and only if $\square \in T_i$ for some $i \ge 0$.

## Expansion

All clauses in the sets $T_i$ are consequences of $S \cup T$, which gives one direction. Conversely, let $S \cup T$ be unsatisfiable. By compactness there is a finite subset $T'$ of $T$ for which $S \cup T'$ is unsatisfiable; take one with as few members as possible. It is not empty, as $S$ is satisfiable. Choose $C \in T'$. Then $(S \cup T') \setminus \{C\}$ is satisfiable, so there is a linear refutation from $S \cup T'$ with top clause $C$. In a linear refutation each resolvent has the clause before it as a parent, and it follows by induction that all clauses of the sequence belong to the sets $T_i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Wos, Robinson and Carson for the completeness of the set-of-support strategy, compare the statement with it, in particular the form of the resolution rule and the treatment of factoring, and give the place.

## Depends on

- [Most general unifier](../first-order-unification/is-mgu.md)

## Proof depends on

- [Linear resolution for first-order clauses](linear-resolution.md)
- [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md)

## Related topics

- [Refutational completeness of first-order resolution](refutational-completeness-of-first-order-resolution.md)

## Sources

- L. Wos, G. A. Robinson and D. F. Carson, "Efficiency and completeness of the set of support strategy in theorem proving", *Journal of the ACM* 12 (1965), 536–541 (not read; unverified).
