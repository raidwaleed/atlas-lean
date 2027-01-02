# Positive normal form of a STRIPS task

A [STRIPS task](../propositional-strips-semantics/task.md) is in *positive normal form* when its set of negative goal atoms is empty and every [operator](../propositional-strips-semantics/operator.md) of the task has an empty set of negative preconditions.

For a task in positive normal form, the positive preconditions of an operator $o$ are called its preconditions and written $\mathrm{pre}(o)$, and the set of positive goal atoms is called the goal. This is not part of the definition.

See [Delete relaxation](delete-relaxation.md) for the task in which every delete list is replaced by the empty set.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group), relaxed planning graph slides. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
- M. Helmert and C. Domshlak, *Landmarks, critical paths and abstractions: what's the difference anyway?*, International Conference on Automated Planning and Scheduling (ICAPS 2009), Definition 1.
