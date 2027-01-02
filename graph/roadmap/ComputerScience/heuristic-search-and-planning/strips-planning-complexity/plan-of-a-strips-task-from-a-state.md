# Plan of a STRIPS task from a state

Let $\Pi$ be a [STRIPS task](../propositional-strips-semantics/task.md) and let $s$ be a [state](../propositional-strips-semantics/state.md), that is, a finite set of atoms. A *plan* of $\Pi$ from $s$ is a finite sequence of operators of $\Pi$ that [executes](../propositional-strips-semantics/executes.md) from $s$ to a [goal state](../propositional-strips-semantics/is-goal-state.md) of $\Pi$. In detail:

- each operator $o$ of the sequence is applicable in the state $t$ that is current when its turn comes: $t$ contains every positive precondition of $o$ and no negative precondition of $o$;
- applying $o$ replaces $t$ by $(t \cup \mathrm{add}(o)) \setminus \mathrm{del}(o)$, where $\mathrm{add}(o)$ and $\mathrm{del}(o)$ are the add list and the delete list of $o$;
- the final state contains every positive goal atom of $\Pi$ and no negative goal atom of $\Pi$.

In particular, the empty sequence is a plan from $s$ exactly when $s$ is a goal state.

See [Valid plan](../propositional-strips-semantics/valid-plan.md) for sequences that start at the initial state and in which an operator that is not applicable leaves the state unchanged, and [Add-then-delete equals delete-then-add for disjoint effects](../propositional-strips-semantics/apply-eq-delete-first-of-disjoint.md) for the other order of adding and deleting. See [Delete relaxation](delete-relaxation.md) for relaxed plans.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group), relaxed planning graph slides. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
- M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009), Preliminaries.
