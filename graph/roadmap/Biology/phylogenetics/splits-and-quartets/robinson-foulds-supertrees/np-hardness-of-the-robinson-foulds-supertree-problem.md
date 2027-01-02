# NP-hardness of the Robinson–Foulds supertree problem

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover $X$.
For an unrooted binary phylogenetic tree $T$ on $X$ let $\mathrm{RF}(T,\mathcal T)$ be the sum that
is minimized in the definition of a [Robinson–Foulds supertree](robinson-foulds-supertree.md).

The *decision problem* is: given $\mathcal T$ and a natural number $k$, is there an unrooted binary
phylogenetic tree $T$ on $X$ with $\mathrm{RF}(T,\mathcal T)\le k$?

**Theorem.** This decision problem is NP-hard. In this sense, finding a Robinson–Foulds supertree of
$\mathcal T$ is NP-hard.

## Depends on

- [Robinson–Foulds supertree](robinson-foulds-supertree.md)

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
