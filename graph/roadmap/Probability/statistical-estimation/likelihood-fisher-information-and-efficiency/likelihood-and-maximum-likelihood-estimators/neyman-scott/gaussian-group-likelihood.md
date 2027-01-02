# Likelihood of one Gaussian group

Let $T\ge0$ be an integer and let $y=(y_1,\ldots,y_T)\in\mathbb R^T$ be the observations of one group. For a candidate mean $a\in\mathbb R$ and a variance $v>0$, the group likelihood $L(a,v)$ is the [likelihood of the iid sample](../iid-likelihood.md) $y$ at the parameter $a$ in the [normal location family](../gaussian-mean-family.md) with variance $v$, that is, the product of the densities of the law $N(a,v)$ at the observations:

$$
L(a,v)=\prod_{t=1}^T\frac{1}{\sqrt{2\pi v}}\exp\!\left(-\frac{(y_t-a)^2}{2v}\right).
$$

For $T=0$ this is the empty product $1$.

See [Closed form of the likelihood of one Gaussian group](closed-form-of-the-gaussian-group-likelihood.md) for the product written as one exponential, and [Gaussian groups with incidental means](gaussian-group-model.md) for the model with several groups.

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=17), Journal of Econometrics 235(2) (2023), 1215–1238, Appendix B.1, (B.1), p. 1230, for the individual likelihood.
