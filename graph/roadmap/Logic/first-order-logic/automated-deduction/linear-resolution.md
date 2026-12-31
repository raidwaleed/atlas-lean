# Linear resolution for first-order clauses

Work in a first-order language without equality. Here a *clause* is a finite set of literals, read as the universal closure of the disjunction of its members, in structures with a nonempty domain. The empty clause $\square$ is false.

Let $C$ and $D$ be clauses, and let $C'$ and $D'$ be variants of them, obtained by renaming variables, that have no variable in common. Let $K \subseteq C'$ and $M \subseteq D'$ be nonempty sets of literals such that all literals in $K$ have the same sign and all literals in $M$ have the opposite sign, and suppose that the atoms of all literals in $K \cup M$ have a [most general unifier](../first-order-unification/is-mgu.md) $\sigma$. Then

$$(C'\sigma \setminus K\sigma) \cup (D'\sigma \setminus M\sigma)$$

is a *resolvent* of $C$ and $D$. This form of the rule contains factoring, as $K$ and $M$ may have several members.

Let $N$ be a set of clauses, finite or infinite. A *linear refutation* from $N$ with *top clause* $C_0 \in N$ is a finite sequence of clauses $C_0, C_1, \dots, C_n = \square$ with $n \ge 0$ such that, for every $i < n$, the clause $C_{i+1}$ is a resolvent of $C_i$ and a clause that belongs to $N$ or is one of $C_0, \dots, C_{i-1}$.

Then $N$ is unsatisfiable if and only if there is a linear refutation from $N$ with some top clause in $N$. Moreover, if $N$ is unsatisfiable, $C \in N$ and $N \setminus \{C\}$ is satisfiable, then there is a linear refutation from $N$ with top clause $C$.

## Expansion

A resolvent is a consequence of its two parents, so a set with a linear refutation is unsatisfiable. For the converse, add a constant symbol if the language has none. If $N$ is unsatisfiable, some finite set of ground instances of clauses of $N$ is unsatisfiable; take such a set that is minimal under inclusion. If $N \setminus \{C\}$ is satisfiable, this set contains an instance of $C$. For a minimal unsatisfiable finite set of ground clauses and any clause $E$ in it, one shows by induction on the number of atoms that there is a linear refutation with top clause $E$. If $E$ is empty, there is nothing to do. Otherwise choose a literal $L$ in $E$. First make $L$ false: leave out the clauses that contain the complement of $L$, and remove $L$ from the others. Every minimal unsatisfiable subset of the resulting set contains the shortened $E$, because a model of the other original clauses makes $E$, and so $L$, false. By induction such a subset has a linear refutation with the shortened $E$ as top clause, and with the original clauses in place of the shortened ones it becomes a linear derivation of $\{L\}$ from $E$. Then make $L$ true: leave out the clauses that contain $L$, and remove the complement of $L$ from the others. A minimal unsatisfiable subset of the resulting set contains a clause that was shortened, because the clauses without $L$ and without its complement have a model. Resolve its original with $\{L\}$, and continue with a linear refutation of this subset from the shortened clause; when an original clause brings the complement of $L$ back, remove it by a resolution with the earlier clause $\{L\}$. Finally each step with ground instances is lifted to a step with the clauses themselves, where on each side all literals are selected whose instance is the literal of the ground step. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Loveland's article and in the book of Chang and Lee for the completeness of linear resolution, compare the statement with it, in particular the form of the resolution rule and the choice of the top clause, and give the place.

## Depends on

- [Most general unifier](../first-order-unification/is-mgu.md)

## Proof depends on

- [Term-generated models of ground instances](../superposition/term-generated-models-of-ground-instances.md)
- [Unification of ranked terms through the curried encoding](../first-order-unification/unification-of-ranked-terms-through-the-curried-encoding.md)
- [Compactness theorem for first-order logic](../../model-theory/compactness-theorem-for-first-order-logic.md), for the finite set of ground instances

## Related topics

- [Refutational completeness of first-order resolution](refutational-completeness-of-first-order-resolution.md)
- [Lifting lemma for first-order resolution](lifting-lemma-for-first-order-resolution.md)

## Sources

- D. W. Loveland, "A linear format for resolution", in: *Symposium on Automatic Demonstration*, Lecture Notes in Mathematics 125, Springer, 1970 (not read; unverified).
- C.-L. Chang and R. C.-T. Lee, *Symbolic Logic and Mechanical Theorem Proving*, Academic Press, 1973 (not read; unverified).
