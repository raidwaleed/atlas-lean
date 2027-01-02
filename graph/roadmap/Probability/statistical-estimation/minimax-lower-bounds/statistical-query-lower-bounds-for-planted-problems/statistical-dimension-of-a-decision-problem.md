# Statistical dimension with average correlation of a decision problem

Let $D$ be a probability measure on a measurable space $\mathcal{X}$, let $\mathcal{D}$ be a set of probability measures on $\mathcal{X}$, and let $\gamma \in \mathbb{R}$. The set $\mathcal{D}$ may be empty or infinite, and it may contain $D$. The decision problem $B(\mathcal{D}, D)$ is to distinguish $D$ from the family $\mathcal{D}$.

A *witness family* is a nonempty finite set $\mathcal{H} \subseteq \mathcal{D}$ of probability measures $D'$ that are absolutely continuous with respect to $D$ and whose densities $\tfrac{dD'}{dD}$ satisfy $\tfrac{dD'}{dD} - 1 \in L^2(D)$. For such an $\mathcal{H}$ let $\mathrm{SDA}(\mathcal{H}, D, \gamma) \in \mathbb{N} \cup \{\infty\}$ be its [statistical dimension relative to $D$ with average correlation $\gamma$](vstat-oracle-statistical-dimension.md). The **statistical dimension of the decision problem** $B(\mathcal{D}, D)$ with average correlation $\gamma$, written $\mathrm{SDA}(B(\mathcal{D}, D), \gamma)$, is the supremum in $\mathbb{N} \cup \{\infty\}$ of the natural numbers $d$ for which some witness family $\mathcal{H}$ has $\mathrm{SDA}(\mathcal{H}, D, \gamma) \ge d$. It is the largest such $d$ when there is one, $\infty$ when these $d$ are unbounded, and $0$ when there is no witness family.

## Remarks

The conditions are on the witness family only, not on the other members of $\mathcal{D}$. In particular, if $\mathcal{D} \subseteq \mathcal{D}'$ for a set $\mathcal{D}'$ of probability measures on $\mathcal{X}$, then $\mathrm{SDA}(B(\mathcal{D}, D), \gamma) \le \mathrm{SDA}(B(\mathcal{D}', D), \gamma)$. This follows from the definition and is not part of it.

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214.
