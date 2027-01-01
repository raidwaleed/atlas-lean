# Relaxed reachable set of a STRIPS task

Let $\Pi$ be a [STRIPS task](../propositional-strips-semantics/task.md) over a finite set of atoms, with operator list $O$. For an [operator](../propositional-strips-semantics/operator.md) $o$, let $\mathrm{pre}(o)$ be its set of positive preconditions and $\mathrm{add}(o)$ its add list. A set $R$ of atoms is *closed* when $\mathrm{pre}(o) \subseteq R$ implies $\mathrm{add}(o) \subseteq R$ for every $o \in O$; negative preconditions are ignored.

Let $s$ be a [state](../propositional-strips-semantics/state.md), that is, a set of atoms. The *relaxed reachable set* from $s$ is the intersection of all closed sets that contain $s$. The set of all atoms is closed, and an intersection of closed sets is closed, so the relaxed reachable set from $s$ is the least closed set that contains $s$.

The relaxed reachable set from $s$ is also the least, among the sets that contain $s$, of the fixed points of the map $R \mapsto R \cup \bigcup \{\mathrm{add}(o) : o \in O,\ \mathrm{pre}(o) \subseteq R\}$. This is not part of the definition.

See [One round of relaxed reachability in a STRIPS task](one-round-of-relaxed-reachability.md) for this map, and [Delete relaxation](delete-relaxation.md) for the task in which every delete list is empty.

## Sources

- Foundations of AI: Automated Planning: Delete Relaxation Heuristics (slides) — University of Basel AI course (Helmert group), relaxed planning graph slides. <https://ai.dmi.unibas.ch/_files/teaching/fs26/ai/slides/ai-f04-handout4.pdf>
