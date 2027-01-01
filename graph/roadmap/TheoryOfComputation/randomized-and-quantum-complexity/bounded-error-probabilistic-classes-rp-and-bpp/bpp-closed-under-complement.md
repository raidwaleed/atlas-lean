# BPP is closed under complement

Let $L$ be a [decision problem](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md) on bitstrings and let $L^c$ accept exactly the strings that $L$ rejects.
Then $L$ belongs to bounded-error probabilistic polynomial time ([$\mathsf{BPP}$](../../complexity-classes/time-and-space-complexity-classes/bpp.md)) if and only if $L^c$ does.
Equivalently, $\mathsf{BPP} = \mathsf{coBPP}$, where $\mathsf{coBPP}$ consists of the problems whose complements lie in $\mathsf{BPP}$.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, <https://doi.org/10.1017/CBO9780511804090> (not read; unverified).
