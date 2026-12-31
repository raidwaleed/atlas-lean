# Metric from the HMC distance transform

Let $a>0$ and $R_1>0$, let $d\ge1$ be an integer, let $\|\cdot\|$ be the Euclidean norm on $\mathbb R^d$, and let $f_{a,R_1}(r)=\int_0^r e^{-a\min\{s,R_1\}}\,ds$ be the [concave distance transform](hmc-concave-distance-transform.md). Then

$$
d_{a,R_1}(x,y)=f_{a,R_1}(\|x-y\|)\qquad(x,y\in\mathbb R^d)
$$

is a metric on $\mathbb R^d$.

## Depends on

- [Concave distance transform for HMC contraction](hmc-concave-distance-transform.md)

## Proof depends on

- [Monotonicity and concavity of the HMC distance transform](hmc-distance-transform-concavity.md)

## Proof sketch

Since the integrand is nonincreasing, the increment of $f_{a,R_1}$ over an interval of length $s\ge0$ in $[0,\infty)$ is at most $f_{a,R_1}(s)$. This gives subadditivity, and with the monotonicity of $f_{a,R_1}$ the Euclidean triangle inequality yields the triangle inequality for $d_{a,R_1}$. The distance of two different points is positive because $f_{a,R_1}$ is strictly increasing with $f_{a,R_1}(0)=0$.

## Remarks

By the [linear bounds for the transform](hmc-distance-transform-linear-bounds.md), $e^{-aR_1}\|x-y\|\le d_{a,R_1}(x,y)\le\|x-y\|$ for all $x,y\in\mathbb R^d$. The two comparison constants do not depend on $d$.

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Ann. Appl. Probab. 30(3) (2020), 1209–1250, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528). In the [arXiv preprint](https://arxiv.org/pdf/1805.00452), see §2.5.2, (25)–(26) and (29)–(30) (p. 13).
