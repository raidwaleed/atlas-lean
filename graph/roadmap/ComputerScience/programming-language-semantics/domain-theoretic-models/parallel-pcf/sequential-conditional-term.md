# The sequential conditional from the parallel one

Let $\sigma$ be a ground type and let $\Omega_\sigma = Y_\sigma\,(\lambda x.\,x)$, where $x$ has type $\sigma$. The *sequential conditional from the parallel one* is the closed term

$$
\lambda p\,a\,b.\ :\supset_\sigma\,p\,(:\supset_\sigma\,p\,a\,\Omega_\sigma)\,(:\supset_\sigma\,p\,\Omega_\sigma\,b)
$$

of type $o \to \sigma \to \sigma \to \sigma$ of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md). The sequential conditional $\supset_\sigma$ itself does not occur in it.

## Related results

- [The sequential conditional is definable](../denote-cond-of-pcond.md): this term and $\supset_\sigma$ have the same denotation

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 4 (the sequential conditional from the parallel one).
