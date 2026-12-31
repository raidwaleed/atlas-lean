# Evaluation of PCF with the parallel conditional

A *program* is a closed term of ground type of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md). The constants of ground type are $\mathit{tt}$ and $\mathit{ff}$, of type $o$, and the numerals $k_n$, of type $\iota$. For a program $M$ and a constant $c$ of the same type, $\mathrm{Eval}_{PA}(M) = c$ means that $M$ reduces to $c$ in finitely many steps, possibly none, of [immediate reduction](immediate-reduction.md).

For a program $M$ of [Plotkin's PCF](pcf-terms.md), in which no parallel conditional occurs, this is written $\mathrm{Eval}(M) = c$.

## Related results

- [`Eval_PA` is well defined](../unique.md): a program has at most one value

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2 (programs and $\mathrm{Eval}$) and Section 4 ($\mathrm{Eval}_{PA}$).
