# Oblivious and semi-oblivious chase termination

The oblivious and the semi-oblivious chase of a set of tuple-generating dependencies on a database instance are the least Herbrand models of the facts of the instance together with the ground instances of a Skolemized program, one program for each chase; a chase terminates on an instance when it has finitely many atoms.

**Programs.** A [*tuple-generating dependency*](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md) (TGD) is a rule

$$
\Phi(\bar x, \bar y) \Rightarrow \exists \bar z\ \Psi(\bar x, \bar z),
$$

where $\Phi$ and $\Psi$ are conjunctions of relational atoms without equality over a finite relational signature $\Sigma$, and $\bar x, \bar y, \bar z$ are tuples of variables ($\bar z$ may be empty, giving a plain Datalog rule). It is *single-head* if $\Psi$ is a single atom. A *program* $\mathcal T$ is a finite set of TGDs in which every argument of every atom is a variable; the signature is *ternary* if every relation symbol has arity at most $3$. A database instance $D$ is a finite $\Sigma$-structure, given by the finitely many rows of its relations; its elements are those that occur in a row.

**Oblivious chase.** Replace each TGD $(i)\ \Phi(\bar x, \bar y) \Rightarrow \exists \bar z\, \Psi(\bar x, \bar z)$ of $\mathcal T$ by the Skolemized rule $\Phi(\bar x, \bar y) \Rightarrow \Psi(\bar x, \bar h_i(\bar x, \bar y))$, with a fresh Skolem function symbol per existential variable, depending on all universally quantified variables of the rule. $\mathrm{Chase}(D, \mathcal T)$ is the [least Herbrand model](../../../programming-language-semantics/effects-modules-and-logic-programming/least-model.md) of the facts of $D$ and the ground instances of the Skolemized program over the elements of $D$ taken as constants. Thus one new tuple of witnesses is created for each tuple $\bar a, \bar b$ satisfying $\Phi$, whether or not a witness already exists.

**Semi-oblivious chase.** The same with Skolem terms depending only on the frontier $\bar x$: one tuple of witnesses for each $\bar a$ such that $\exists \bar y\, \Phi(\bar a, \bar y)$ holds.

Both chases are defined in the same way for an arbitrary set of TGDs, also if their atoms contain constants; a constant then stands for itself.

**Termination.** For either variant, the $\mathcal T$-chase *terminates on* $D$ if $\mathrm{Chase}(D, \mathcal T)$ is finite. The *all-instances termination problem* asks, for a given program $\mathcal T$, whether the $\mathcal T$-chase terminates on every finite database instance $D$.

**Critical instance.** An element $a_\Sigma$ of $D$ is a *well of positivity* if $R(a_\Sigma, \dots, a_\Sigma)$ holds for every $R \in \Sigma$. Let $D_\Sigma$ be the instance in which every relation has exactly one row, $(a_\Sigma, \dots, a_\Sigma)$, with one fixed element $a_\Sigma$. If some relation symbol has positive arity, $a_\Sigma$ is the only element of $D_\Sigma$, and it is a well of positivity.

## Remarks

The source's claims beyond the statement above. For a program $\mathcal T$, the chase is finite if and only if its terms have bounded depth. The order in which matches are processed does not affect the result, up to the names of the new elements, provided every match is eventually processed. Both variants are eager, in contrast with the [standard (restricted) chase](restricted-chase-sequences.md), which adds witnesses only for matches whose head is not yet satisfied and therefore depends on the order of steps. In terms of triggers (pairs of a TGD and a match of its body), the oblivious chase applies every trigger exactly once and the semi-oblivious chase one trigger for each match of the frontier, whether or not the head is already satisfied; the Skolemized programs above compute the same result, up to the names of the new elements. Marnette's critical-instance lemma states that [one critical instance suffices for oblivious chase termination](oblivious-chase-critical-instance.md). Consequently all-instances termination of the oblivious and semi-oblivious chase is recursively enumerable.

Derived here, the reason for the claim on bounded depth: a program has finitely many Skolem function symbols, $\Sigma$ finitely many relation symbols and $D$ finitely many elements, so only finitely many atoms have terms of a given depth at most.

For an infinite signature the two chases, their termination on an instance, the all-instances termination problem and wells of positivity are defined in the same way. For an instance as above, with its finitely many rows, the claim on bounded depth holds there as well, since only finitely many relation symbols occur in the instance and in the program. The claim for an infinite signature is not part of the formal statement.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", in *Automata, Languages, and Programming (ICALP 2014), Part II*, Lecture Notes in Computer Science 8573, Springer, 2014, pp. 293–304, <https://doi.org/10.1007/978-3-662-43951-7_25>; read as arXiv:1401.4840v2, <https://arxiv.org/abs/1401.4840v2>: Section 1 and Section 3.1 ("The well of positivity", with Lemma 3 on the critical instance), in the numbering of that version.
