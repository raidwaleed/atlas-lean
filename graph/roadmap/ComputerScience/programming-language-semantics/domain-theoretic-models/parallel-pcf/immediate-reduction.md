# Immediate reduction of PCF with the parallel conditional

Immediate reduction $\to$ is the least relation between closed terms of the same type of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md) that satisfies the rules below. In them $\sigma$ is a ground type, $\tau$ is a type and $m$ is a natural number, both sides are closed terms, and $[N/x]M$ is the result of substituting $N$ for $x$ in $M$.

- $(\lambda x.\,M)\,N \to [N/x]M$ and $Y_\tau\,M \to M\,(Y_\tau\,M)$.
- $\supset_\sigma\,\mathit{tt}\,M\,N \to M$ and $\supset_\sigma\,\mathit{ff}\,M\,N \to N$.
- $(+1)\,k_m \to k_{m+1}$ and $(-1)\,k_{m+1} \to k_m$.
- $Z\,k_0 \to \mathit{tt}$ and $Z\,k_{m+1} \to \mathit{ff}$.
- $:\supset_\sigma\,\mathit{tt}\,M\,N \to M$ and $:\supset_\sigma\,\mathit{ff}\,M\,N \to N$.
- $:\supset_\sigma\,L\,c\,c \to c$ for every constant $c$ of type $\sigma$, which is $\mathit{tt}$ or $\mathit{ff}$ if $\sigma = o$ and a numeral if $\sigma = \iota$.
- If $M \to M'$, then $M\,N \to M'\,N$, and also $F\,M \to F\,M'$ when $F$ is one of $\supset_\sigma$, $(+1)$, $(-1)$, $Z$, $:\supset_\sigma$, $:\supset_\sigma\,L$ and $:\supset_\sigma\,L\,N$.

By the last rule, terms are reduced in the function part of an application, in the argument of $(+1)$, $(-1)$ and $Z$, in the test of $\supset_\sigma$ and in each of the three arguments of $:\supset_\sigma$. No rule applies to $(-1)\,k_0$. On the closed terms of [Plotkin's PCF](pcf-terms.md), which contain no parallel conditional, this is the call-by-name reduction of PCF.

## Remarks

The source's claims beyond the statement above. Plotkin's immediate reduction relates terms in general, not only closed ones (Section 2). With the parallel conditional it is no longer deterministic (Section 4, pages 236–237).

## Related results

- [Reduction of PCF is deterministic](../deterministic.md): on terms without the parallel conditional
- [One-step diamond property](../diamond.md)
- [Reduction is Church–Rosser](../church-rosser.md)

## Background

- [Call-by-name reduction step of PCF](../../pcf-and-computational-adequacy/step.md): the PCF with natural numbers as its only ground type, in which the predecessor of zero is zero

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2, rules (I1)–(I6) and (II1)–(II3), and Section 4, pages 236–237 (the rules for the parallel conditional).
