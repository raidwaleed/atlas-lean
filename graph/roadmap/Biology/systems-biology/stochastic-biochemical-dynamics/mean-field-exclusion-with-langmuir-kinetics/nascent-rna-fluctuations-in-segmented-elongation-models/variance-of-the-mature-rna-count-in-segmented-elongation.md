# Variance of the mature RNA count in segmented elongation

In the [telegraph model with segmented elongation](telegraph-model-of-segmented-elongation.md) with $L \ge 1$ segments, let $s_u, k, d_m > 0$ and $s_b, r, d \ge 0$, and put

$$\alpha = \frac{k + d}{k + d + s_u + s_b}, \qquad \theta = \frac{d_m}{d_m + s_u + s_b}, \qquad \gamma = \frac{k + d}{k + d + d_m}.$$

With the numbers $m_{L+1}$, $w_{ij}$ and $c_{ij}$ of [Lyapunov equation of a telegraph promoter with segmented elongation](lyapunov-equation-of-a-telegraph-promoter-with-segmented-elongation.md) and $m = m_{L+1}$,

$$c_{L+1,L+1} = m + m^2\,\frac{s_b}{s_u}\Big(\gamma^L\,\theta\,\alpha^L + (1 - \gamma)\sum_{q=0}^{L-1}\gamma^q\,w_{L-q,L}\Big).$$

See [Means and covariances of the promoter state and the counts in segmented elongation](means-and-covariances-in-segmented-elongation.md) for the hypotheses under which $c_{L+1,L+1}$ is the variance of the number $n$ of mature RNAs.

## Sources

- T. Filatova, N. Popović, R. Grima, "Statistics of nascent and mature RNA fluctuations in a stochastic model of transcriptional initiation, elongation, pausing, and termination", Bulletin of Mathematical Biology 83 (2021) 3, Section 2.2, Proposition 2, Equations (4e)–(4f), and Appendix B, Equation (B.24) (not read; unverified), <https://doi.org/10.1007/s11538-020-00827-7> (PMC7755674).
