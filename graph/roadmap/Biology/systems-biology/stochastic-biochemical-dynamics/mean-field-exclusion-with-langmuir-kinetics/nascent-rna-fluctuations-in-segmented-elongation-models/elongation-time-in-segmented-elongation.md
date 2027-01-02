# Elongation time in the telegraph model with segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md), let $k > 0$ and $d \ge 0$. The probability that a polymerase completes elongation is $\mu^L > 0$ with $\mu = k/(k + d)$. Conditional on reaching termination, the time from initiation to termination is Erlang with shape $L$ and rate $k + d$: mean $L/(k + d)$ and coefficient of variation $1/\sqrt{L}$.

For $k = 0 < d$ the completion probability is still $\mu^L = 0$, but conditioning on completion is undefined.

## Depends on

- [The telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md)

## Proof depends on

None.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2 and Appendix A, <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
