# Integrating out a Gaussian group mean

For $T\ge 2$ real observations $y_{it}$ in a Neyman–Scott group $i$, write $\bar y_i$ for their average and $Q_i=\sum_{t=1}^T(y_{it}-\bar y_i)^2$. For $a\in\mathbb R$ and $v>0$ let $L_i(a,v)$ be the likelihood of the group at the mean $a$ and the variance $v$, the product of the densities of $N(a,v)$ at $y_{i1},\ldots,y_{iT}$. For every $v>0$, integrating $L_i(a,v)$ over $a$ with unit weight gives

$$
\int_{\mathbb R} L_i(a,v)\,da
=\frac{1}{\sqrt T}(2\pi v)^{-(T-1)/2}\exp\!\left(-\frac{Q_i}{2v}\right).
$$

## Remarks

The source's claims beyond the statement above. Schumann, Severini and Tripathi, Remark 6.1(ii), identify this integrated likelihood with the conditional likelihood in the Neyman–Scott model. This is meant up to a factor that does not depend on $v$: in orthonormal coordinates of the space of the residuals $y_{it}-\bar y_i$, the conditional density of the observations given $\bar y_i$ is $\sqrt T$ times the integral above.

## Depends on

- [Likelihood of one Gaussian group](gaussian-group-likelihood.md)
- [Sum of squares about the mean of one group](sum-of-squares-about-one-group-mean.md)

## Proof depends on

- [Closed form of the likelihood of one Gaussian group](closed-form-of-the-gaussian-group-likelihood.md)
- [Gaussian integral](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): after writing $\sum_t(y_{it}-a)^2=Q_i+T(\bar y_i-a)^2$, integrate $\exp(-T(a-\bar y_i)^2/(2v))$ over $a$.

## Related topics

- [Gaussian groups with incidental means](gaussian-group-model.md)

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=18), Journal of Econometrics 235(2) (2023), 1215–1238, Appendix B.2, display before (B.10), p. 1231, for the integral; Remarks 5.1 and 6.1(ii), pp. 1219 and 1221, for conditioning.
