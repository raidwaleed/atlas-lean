# Operational equivalence of PCF with the parallel conditional

Let $M$ and $N$ be terms of the same type of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md), and let $\Gamma$ be a finite list of typed variables that contains all their free variables. Then $M \simeq_{PA} N$ holds exactly when both $M \sqsubseteq_{PA} N$ and $N \sqsubseteq_{PA} M$ hold in the [operational preorder](operational-preorder.md).

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 4 (operational equivalence).
