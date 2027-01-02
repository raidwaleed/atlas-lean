# PCF with the parallel conditional

The types of Plotkin's PCF are built from two ground types, $o$ (truth values) and $\iota$ (natural numbers), by forming function types $\sigma \to \tau$. PCF with the parallel conditional, $\mathcal{L}_{PA}$, is the simply typed λ-calculus over these types with the following constants:

- the truth values $\mathit{tt}$ and $\mathit{ff}$, of type $o$;
- a numeral $k_n$ for every natural number $n$, of type $\iota$;
- the successor $(+1)$ and the predecessor $(-1)$, of type $\iota \to \iota$;
- the zero test $Z$, of type $\iota \to o$;
- for each ground type $\sigma$, the sequential conditional $\supset_\sigma$ and the parallel conditional $:\supset_\sigma$, both of type $o \to \sigma \to \sigma \to \sigma$;
- for each type $\sigma$, the fixed-point combinator $Y_\sigma$, of type $(\sigma \to \sigma) \to \sigma$.

Terms are typed in a context $\Gamma$, a finite list of variables with their types. The terms in the context $\Gamma$ are the variables of $\Gamma$, the constants above, the abstractions $\lambda x.\,M$ of type $\sigma \to \tau$, where $M$ is a term of type $\tau$ in the context $\Gamma$ extended by a variable $x$ of type $\sigma$, and the applications $M\,N$ of type $\tau$, where $M$ of type $\sigma \to \tau$ and $N$ of type $\sigma$ are terms in the context $\Gamma$. Terms that differ only in the names of their bound variables are the same term. A term is closed if its context is empty.

## Related results

- [Immediate reduction of PCF with the parallel conditional](parallel-pcf/immediate-reduction.md)
- [The standard interpretation of PCF with the parallel conditional](parallel-pcf/standard-interpretation.md)
- [The operational preorder of PCF with the parallel conditional](parallel-pcf/operational-preorder.md)

## Background

- [PCF terms](../pcf-and-computational-adequacy/tm.md): a PCF with natural numbers as its only ground type, without the parallel conditional

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2 (the types, constants and terms of PCF) and Section 4, pages 236–237 (the definition of $\mathcal{L}_{PA}$).
