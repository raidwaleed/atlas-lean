# Minimum normalized coverage depth for perfect reconstruction

In the [circular shotgun sampling model](iid-circular-shotgun-sampling-model.md), an assembly algorithm maps the reads $\mathcal R$ to an estimated whole sequence $\hat s=\hat s(\mathcal R)$ of length $G$. The reads do not show where the numbering of the circle starts, so perfect reconstruction means that $\hat s$ is a rotation of $s$: there is an integer $k$ with $\hat s_i=s_{i+k}$ for every $i$. Its error event is

$$
\mathcal E=\{\hat s\text{ is not a rotation of }s\},
$$

with probability taken over the random DNA sequence and the sampling locations.

For $0<\varepsilon<1$, let $N_{\min}(\varepsilon,G,L)$ be the minimum number of reads for which an assembly algorithm reconstructs with probability at least $1-\varepsilon$, taking the value $\infty$ when no finite number of reads attains that probability. Let $N_{\mathrm{cov}}(\varepsilon,G,L)$ be the minimum number of reads that achieve complete coverage—meaning every nucleotide is [covered by at least one read](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/covers.md)—with probability at least $1-\varepsilon$.

Throughout, $\log$ denotes the natural logarithm. Fix $\bar L>0$ and let $L=L(G)$ be positive integers with $L/\log G\to\bar L$ as $G\to\infty$. The minimum normalized coverage depth is the limiting ratio

$$
c_{\min}(\bar L)
=
\lim_{G\to\infty,\ L/\log G\to\bar L}
\frac{N_{\min}(\varepsilon,G,L)}
     {N_{\mathrm{cov}}(\varepsilon,G,L)},
$$

whenever this limit exists and is the same for every such choice of $L(G)$.

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Read covering a base of a circular genome](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/covers.md)

## Proof depends on

None.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2.1. <https://arxiv.org/abs/1203.6233>
