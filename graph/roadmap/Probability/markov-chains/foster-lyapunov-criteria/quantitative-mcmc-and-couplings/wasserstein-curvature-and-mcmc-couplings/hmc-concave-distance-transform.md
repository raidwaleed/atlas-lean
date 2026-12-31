# Concave distance transform for HMC contraction

For real parameters $a$ and $R_1$, the concave distance transform is the function $f_{a,R_1}:\mathbb R\to\mathbb R$ given by

$$
f_{a,R_1}(r)=\int_0^r e^{-a\min\{s,R_1\}}\,ds,
$$

where for $r<0$ the integral from $0$ to $r$ means $-\int_r^0 e^{-a\min\{s,R_1\}}\,ds$.

See [Monotonicity and concavity of the HMC distance transform](hmc-distance-transform-concavity.md) and [Linear bounds for the HMC distance transform](hmc-distance-transform-linear-bounds.md) for its properties, and [Metric from the HMC distance transform](hmc-distance-transform-metric.md) for the distance on $\mathbb R^d$.

## Remarks

The intended ranges are $a>0$, $R_1>0$ and $r\ge0$. In these ranges the slope $e^{-a\min\{r,R_1\}}$ of the transform decreases on $[0,R_1]$ from $1$ to $e^{-aR_1}$ and is constant on $[R_1,\infty)$. For exact HMC with integration time $T>0$ and separation parameter $\mathcal R\ge0$, the authors use $a=T^{-1}$ and $R_1=\tfrac52(\mathcal R+T)$. The numbered locators refer to the arXiv preprint rather than the refereed journal version. This is not part of the definition.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see §2.5.2, (25)–(26) and (29)–(30) (p. 13).
