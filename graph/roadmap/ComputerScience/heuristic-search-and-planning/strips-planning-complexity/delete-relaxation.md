# Delete relaxation

Let $\Pi$ be a [STRIPS task](../propositional-strips-semantics/task.md). The *delete relaxation* of $\Pi$ is the STRIPS task with the same initial state, the same positive and negative goal atoms and the same list of [operators](../propositional-strips-semantics/operator.md), except that the delete list of each operator is replaced by the empty set. The positive preconditions, the negative preconditions and the add list of each operator are kept.

A *relaxed plan* of $\Pi$ from a state $s$ is a [plan](plan-of-a-strips-task-from-a-state.md) of the delete relaxation of $\Pi$ from $s$. This is not part of the definition above.

See [Positive normal form of a STRIPS task](positive-normal-form-of-a-strips-task.md) and [Relaxed reachable set of a STRIPS task](relaxed-reachable-set-of-a-strips-task.md) for two related notions.

## Remarks

Tasks with negative preconditions or goals must first be compiled to positive normal form before items 1 and 3 of [Relaxed solvability of STRIPS tasks in positive normal form](relaxed-solvability-is-polynomial-and-necessary.md) are used for them: the relaxation drops every deletion, and a deletion can be what makes a negative precondition or goal true.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group), relaxed planning graph slides. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
