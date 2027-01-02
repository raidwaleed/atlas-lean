# Affinely dependent grid-like patterns

Let $M$ grid modules have periods $\lambda_1,\dots,\lambda_M\ge1$, and let $C_\lambda$ be the set of their [grid-like patterns](grid-like-patterns-of-a-modular-grid-code.md): the vectors $c\in\mathbb R^{\lambda_1}\times\dots\times\mathbb R^{\lambda_M}$ whose entries $c_{m,i}$ lie in $\{0,1\}$ and sum to one over the cells $i$ of each module $m$. Suppose that two different modules $m_1$ and $m_2$ have at least two cells each: $\lambda_{m_1}\ge2$ and $\lambda_{m_2}\ge2$.

Then there are four distinct patterns $p_{a,b}\in C_\lambda$, indexed by $a,b\in\{0,1\}$, that are affinely dependent.

See [General position of grid-like patterns and Cover's count](general-position-of-grid-like-patterns-and-covers-count.md) for general position.

## Proof sketch

Fix the active cells of the modules other than $m_1$ and $m_2$. Let $p_{a,b}$ be the pattern whose active cell in $m_1$ is the first cell if $a=0$ and the second one if $a=1$, and whose active cell in $m_2$ is chosen in the same way by $b$. Then $p_{0,0}+p_{1,1}=p_{0,1}+p_{1,0}$.

## Sources

- M. Y. Yim, L. A. Sadun, I. R. Fiete, T. Taillefumier, "Place-cell capacity and volatility with grid-like inputs", eLife 10 (2021) e62702, Appendix 1, the remark after Equation (17), <https://doi.org/10.7554/eLife.62702>, PMCID PMC8294848.
