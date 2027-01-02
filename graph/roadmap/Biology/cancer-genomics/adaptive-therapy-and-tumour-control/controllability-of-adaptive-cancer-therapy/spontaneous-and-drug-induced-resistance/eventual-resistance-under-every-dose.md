# Eventual resistance in the sensitive-resistant model

Take the [sensitive-resistant model with drug-induced resistance](well-posedness-of-the-sensitive-resistant-model.md) with $\epsilon > 0$, $\alpha \ge 0$, $d \ge 0$, $p_r > 0$, and let $\mathcal{T} = \{(S,R) : S, R \ge 0,\ S + R \le 1\}$. Let $u$ be a bounded measurable dose with values in $[0, u_{\max}]$ on $[0,\infty)$, and let $(S, R)$ be a solution with an initial condition in $\mathcal{T} \setminus \{(0,0)\}$.

**Theorem (eventual resistance).** $(S(t), R(t)) \to (0, 1)$ as $t \to \infty$.

The excluded initial condition is [an equilibrium for every dose](the-tumour-free-state-is-an-equilibrium.md).

## Depends on

- [Admissible parameters of the resistance model](../admissible-2.md)
- [Bounded measurable dose](../is-dose.md)
- [Carathéodory solution of the resistance model](../is-solution-2.md)
- [Triangle of physical tumour states](../triangle.md)

## Proof depends on

- [Well-posedness of the sensitive-resistant model with drug-induced resistance](well-posedness-of-the-sensitive-resistant-model.md), for the invariance of $\mathcal{T}$

## Expansion

It remains to compare the statement with Theorem 2 of the source and with the declaration recorded as its counterpart.

## Related results

- [Asymptotic resistance](../tendsto-resistant.md), the same limit in the setting of the pages on time-optimal dosing

## Sources

- J. M. Greene, J. L. Gevertz, E. D. Sontag, "Mathematical approach to differentiate spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical Cancer Informatics 3 (2019) 1–20, Appendix, Theorem 2, <https://doi.org/10.1200/cci.18.00087>, PMCID PMC6873992.
