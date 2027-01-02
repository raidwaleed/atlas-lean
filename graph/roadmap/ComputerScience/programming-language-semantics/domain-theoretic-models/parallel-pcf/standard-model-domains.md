# Domains of the standard model of PCF

The standard model gives each type $\sigma$ of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md) a domain $D_\sigma$. It is an ω-complete partial order, defined by recursion on the type:

- $D_o = \{\bot, \mathit{tt}, \mathit{ff}\}$ and $D_\iota = \{\bot, 0, 1, 2, \dots\}$ are flat, that is, $x \sqsubseteq y$ exactly when $x = \bot$ or $x = y$;
- $D_{\sigma \to \tau}$ is the set of all [ω-Scott-continuous maps](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/omega-scott-continuous.md) from $D_\sigma$ to $D_\tau$, ordered pointwise, so that $f \sqsubseteq g$ exactly when $f(d) \sqsubseteq g(d)$ for every $d \in D_\sigma$.

Such a map is monotone and preserves the least upper bound of every increasing sequence $d_0 \sqsubseteq d_1 \sqsubseteq d_2 \sqsubseteq \cdots$.

## Remarks

The source's claims beyond the statement above. Plotkin defines domains and continuous maps with directed sets in place of increasing sequences (Section 2).

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2 (the standard model).
