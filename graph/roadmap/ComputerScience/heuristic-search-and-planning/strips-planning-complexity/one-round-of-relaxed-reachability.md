# One round of relaxed reachability in a STRIPS task

Let $\Pi$ be a [STRIPS task](../propositional-strips-semantics/task.md) with operator list $O$. For an [operator](../propositional-strips-semantics/operator.md) $o$, let $\mathrm{pre}(o)$ be its set of positive preconditions and $\mathrm{add}(o)$ its add list. *One round of relaxed reachability* sends a finite set $R$ of atoms to the finite set

$$
R \cup \bigcup \{\mathrm{add}(o) : o \in O,\ \mathrm{pre}(o) \subseteq R\}.
$$

Negative preconditions are ignored.

See [Relaxed reachable set of a STRIPS task](relaxed-reachable-set-of-a-strips-task.md) for the set that belongs to a state.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group), relaxed planning graph slides. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
