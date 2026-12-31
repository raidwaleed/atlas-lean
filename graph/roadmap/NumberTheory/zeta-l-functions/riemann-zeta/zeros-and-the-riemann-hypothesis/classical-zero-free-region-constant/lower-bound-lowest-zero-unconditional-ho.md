# Lower Bound lowest Zero unconditional holds

The statement that for some `γ₁` with `IsLowestPositiveZetaZeroOrdinate γ₁` (`2 ≤ γ₁`,
`riemannZeta (Complex.mk (1 / 2) γ₁) = 0`, and `γ₁ ≤ s.im` for every zero `s` with `0 < s.im`),
`2 / log γ₁ ≤ classicalZeroFreeRegionConstant` (`lowerBound_lowestZero_unconditional`). The constant
$C_8$ on the right is the infimum of the admissible constants, the real numbers $R > 0$ such that
$\zeta(\sigma + it) \ne 0$ whenever $|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

Record 8a of Optimization Constants in Mathematics (teorth/optimizationproblems at commit 2c1968cd,
26 September 2026) lists the unconditional lower bound $C_8 \ge 2/\log\gamma_1 \approx 0.755106$,
where $\gamma_1 = 14.1347\ldots$ is the ordinate of the lowest zero of the zeta function. Its
comment gives the reason: that zero has real part $1/2$, so every admissible $R$ satisfies
$1/2 \le 1 - 1/(R \log \gamma_1)$.

## Sources

- Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems), constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, known lower bounds; Wikipedia, Riemann hypothesis: first nontrivial zeros at imaginary parts ±14.135, https://en.wikipedia.org/wiki/Riemann_hypothesis.
