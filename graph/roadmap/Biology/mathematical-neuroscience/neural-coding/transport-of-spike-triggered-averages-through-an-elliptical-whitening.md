# Transport of spike-triggered averages through an elliptical whitening

Let $S=AZ$ be a random stimulus in $\mathbb R^d$, $d\ge 1$, where $A$ is an invertible real matrix and $Z$ is spherically symmetric about zero. Assume $E\|S\|^2 < \infty$ and $\Sigma=E[SS^{\mathsf T}]$ is positive definite. On the same probability space let $Y\in\{0,1\}$ indicate a spike. For a nonzero filter $w\in\mathbb R^d$ and a Borel function $N:\mathbb R\to[0,1]$, suppose

$$T=w\cdot S,\qquad E[Y\mid\sigma(S)]=N(T)\ \text{almost surely},\qquad p=E[N(T)]>0.$$

Both $E[\|S\|N(T)]$ and $E[|T|N(T)]$ are finite. Define

$$c=\frac{E[TN(T)]}{p\,w^{\mathsf T}\Sigma w}.$$

For every invertible real whitening matrix $W$ with $W\Sigma W^{\mathsf T}=I_d$, put $X=WS$ and $u=(W^{-1})^{\mathsf T}w$. The population spike-triggered averages satisfy

$$E[X\mid Y=1]=cu,\qquad M=E[S\mid Y=1]=c\Sigma w.$$

The corrected average $\Sigma^{-1}M$ spans the filter line $\mathbb R w$ if and only if $E[TN(T)]\ne 0$. When this moment is zero, both averages vanish, including for a positive constant response.

## Depends on

- [Whitening every invertible elliptical representation](whitening-every-invertible-elliptical-representation.md): the uncentered second moment and the inverse transpose acting on the filter.
- [The stimulus law given a spike in a linear–nonlinear model](ln-spike-conditioned-stimulus-law.md): the response model and the population mean conditional on a spike.

## Proof depends on

- [Filter recovery by the spike-triggered average under spherical symmetry](spherical-spike-triggered-average.md): the conditional mean in whitened coordinates, including zero gain.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the bound on the filter coordinate.

## Expansion

Separate the transport of the conditional mean from the criterion for recovering a nonzero direction in the original coordinates.

## Sources

- L. Paninski, *Convergence properties of three spike-triggered analysis techniques*, Network: Comput. Neural Syst. 14 (2003), 437–464, Theorem 1 (not read; unverified), for the original-coordinate formula at nonzero gain. The transport formulas for every whitening matrix and the zero-gain case are derived here.
