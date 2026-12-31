# The operational preorder of PCF with the parallel conditional

Let $M$ and $N$ be terms of the same type of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md), and let $\Gamma$ be a finite list of typed variables that contains all their free variables. Then $M \sqsubseteq_{PA} N$ holds exactly when for every context $C$ such that $C[M]$ and $C[N]$ are programs, and for every constant $c$ of their common ground type,

$$
\mathrm{Eval}_{PA}(C[M]) = c \quad\text{implies}\quad \mathrm{Eval}_{PA}(C[N]) = c,
$$

where programs and $\mathrm{Eval}_{PA}$ are those of [evaluation](evaluation.md).

A context is a term in which a hole stands for some of the subterms, any number of them, also inside abstractions. The term $C[M]$ has $M$ in every occurrence of the hole. At each occurrence, every variable of $\Gamma$ stands for a variable of the same type that is bound there by an abstraction of $C$, and different variables of $\Gamma$ stand for different ones. The context fixes these choices, and they may differ from one occurrence to another.

## Remarks

The source's claims beyond the statement above. Plotkin puts the same term, with the same names of variables, into every hole of a program context (Section 4).

## Background

- [Contextual approximation in PCF](../../pcf-and-computational-adequacy/ctx-approx.md): the same kind of preorder for the PCF with natural numbers as its only ground type, in which the predecessor of zero is zero

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2 (contexts) and Section 4 (the operational preorder).
