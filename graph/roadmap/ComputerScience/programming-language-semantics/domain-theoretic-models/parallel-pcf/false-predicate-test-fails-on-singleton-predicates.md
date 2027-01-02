# A test of the false predicate in parallel PCF fails on almost all singleton predicates

Let $\mathcal{L}_{PA}$ be [Plotkin's PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md), with its standard interpretation $\mathcal{A}_{PA}[\![\cdot]\!]$: flat ground domains $D_\iota = \{\bot, 0, 1, \dots\}$ and $D_o = \{\bot, \mathit{tt}, \mathit{ff}\}$, and all continuous functions at arrow types. Let $\alpha$ be a variable of type $\iota \to o$, and let $E$ be a term of $\mathcal{L}_{PA}$ of ground type whose only free variable is $\alpha$. Let $F$ be a closed term of type $\iota \to o$ whose denotation is the constant function with value $\mathit{ff}$ (also at $\bot$), and for each $n \ge 0$ let $T_n$ be a closed term of type $\iota \to o$ whose denotation $t_n$ has $t_n(n) = \mathit{tt}$ and $t_n(x) = \bot$ for every $x \ne n$, including $x = \bot$.

If the denotation of $E[F/\alpha]$ is the denotation of a constant $c$ (so it is not $\bot$), then for all but finitely many $n$ the denotation of $E[T_n/\alpha]$ is $\bot$ or the denotation of $c$.

In particular, there is no such $E$ for which $E[F/\alpha]$ and $E[T_n/\alpha]$ have distinct denotations, both different from $\bot$, for infinitely many $n$.

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)

## Proof depends on

- [Computational adequacy for PCF with the parallel conditional](parallel-pcf-adequacy.md)
- [Reduction is Church–Rosser](../church-rosser.md)
- [Constants of ground type are normal forms](../not-step.md)

## Expansion

Compare the statement and its proof, an induction on the number of reduction steps of $E[F/\alpha]$, with the argument of Section 5 of Plotkin's article, pages 250–251.

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, Section 5, pages 250–251 (not read; unverified), for the finite-reduction argument that this statement replaces.

The statement and its proof are derived here.
