# Prime Number Theorem Error Term holds

The statement that `primeCountingReal x - offsetLogarithmicIntegral x` is
`O(x * exp (-√(log x / classicalZeroFreeRegionConstant)))` as `x → ∞`
(`primeNumberTheoremErrorTerm`).
Here `primeCountingReal x` is $\pi(x)$, the number of primes up to $x$,
`offsetLogarithmicIntegral x` is $\int_2^x dt/\log t$, and `classicalZeroFreeRegionConstant` is
$C_8$, the infimum of the real numbers $R > 0$ such that $\zeta(\sigma + it) \ne 0$ whenever
$|t| \ge 2$ and $\sigma > 1 - 1/(R \log |t|)$.

The catalogue Optimization Constants in Mathematics remarks that the prime number theorem holds with
an error term of classical form that depends on its constant $C_8 = R$:
$\pi(x) = \mathrm{Li}(x) + O(x \exp(-\sqrt{(\log x)/R}))$.

## Sources

- Optimization Constants in Mathematics (crowdsourced repository teorth/optimizationproblems), constant C₈, `constants/8a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, https://github.com/teorth/optimizationproblems, additional comments.
