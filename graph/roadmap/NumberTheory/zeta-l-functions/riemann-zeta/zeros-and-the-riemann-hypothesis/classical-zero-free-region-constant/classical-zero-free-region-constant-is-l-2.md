# Classical Zero Free Region Constant is Least holds

The statement that `admissibleConstants` is nonempty and bounded below and that
`classicalZeroFreeRegionConstant`, its infimum, is its least element
(`classicalZeroFreeRegionConstant_isLeast`).
Here `admissibleConstants` is the set of real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$
whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$; its infimum is called $C_8$ below.

The catalogue Optimization Constants in Mathematics describes its constant $C_8 = R$ as the smallest
one for which the Riemann zeta function has no zero $\sigma + it$ with $|t| \ge 2$ and
$\sigma > 1 - 1/(R \log |t|)$.

Mossinghoff, Trudgian and Yang (2024; arXiv:2212.06867, abstract) prove that the zeta function has
no zero $\sigma + it$ with $|t| \ge 2$ and $\sigma \ge 1 - 1/(5.558691 \log |t|)$. As of commit
2c1968cd (26 September 2026), the catalogue lists for $C_8$ the lower bound
$2/\log\gamma_1 \approx 0.755106$, where $\gamma_1$ is the ordinate of the lowest zero of the zeta
function, with the remark that it is optimal if the Riemann hypothesis holds, and the upper bound
$4.896$ from Bellotti, Trudgian and Yang (2026, unrefereed). Yang's PhD thesis (2025, §1.3, p. 11)
states, as its Theorem 1.1, that $\zeta(\sigma + it)$ has no zero with $t \ge 2$ and
$\sigma > 1 - 1/(4.862 \log t)$.

## Sources

- Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems), constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, description of constant, known upper bounds and known lower bounds; M. J. Mossinghoff, T. S. Trudgian and A. Yang, Explicit zero-free regions for the Riemann zeta-function, Res. Number Theory 10 (2024), no. 1, paper no. 11, https://doi.org/10.1007/s40993-023-00498-y; A. Yang, Explicit zero-free regions for the Riemann zeta-function, PhD thesis, The University of New South Wales, Canberra, August 2025, §1.3, p. 11, https://doi.org/10.26190/unsworks/31825, https://unsworks.unsw.edu.au/server/api/core/bitstreams/5a1ee4c0-45d5-46c8-ba39-7d70bc8b72b1/content.
