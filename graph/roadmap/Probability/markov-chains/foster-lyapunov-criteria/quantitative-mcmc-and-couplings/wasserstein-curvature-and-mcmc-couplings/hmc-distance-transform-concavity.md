# Monotonicity and concavity of the HMC distance transform

Let $a>0$ and $R_1>0$, and let $f_{a,R_1}(r)=\int_0^r e^{-a\min\{s,R_1\}}\,ds$ be the [concave distance transform](hmc-concave-distance-transform.md). Then $f_{a,R_1}(0)=0$, and on $[0,\infty)$ the function $f_{a,R_1}$ is strictly increasing and concave. On $[R_1,\infty)$ it is affine with slope $e^{-aR_1}$.

## Depends on

- [Concave distance transform for HMC contraction](hmc-concave-distance-transform.md)

## Proof depends on

None.

## Proof sketch

The integrand is continuous, positive and nonincreasing in $s$, and it is constant for $s\ge R_1$.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see §2.5.2 (p. 13) for the transform.

## Related topics

- [Linear bounds for the HMC distance transform](hmc-distance-transform-linear-bounds.md)
