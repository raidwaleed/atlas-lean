# Reverse moment matching with a Gaussian component for generalized Wigner matrices

Fix a real $p\ge 4$. For each $N\ge 2$ let $H_N=(h_{ij})$ be real symmetric ($\beta=1$)
or complex Hermitian ($\beta=2$), with independent centered upper-triangular entries.
Write $v_{ij}=\mathbb E|h_{ij}|^2$. Assume, with constants $c,C,L>0$ independent of size and indices,

$$
\sum_j v_{ij}=1,\qquad c\le N v_{ij}\le C,\qquad
\mathbb E|\sqrt N h_{ij}|^p\le L.
$$

For each complex off-diagonal entry require comparable real and imaginary variances
(with uniform constants), and either independence of the two components or a covariance
matrix proportional to the identity. The diagonal is real.

Let $G_N$ have the matching GOE or GUE law: independent centered Gaussian coordinates
above and on the diagonal, off-diagonal variance $1/N$ (split equally in the complex case)
and diagonal variance $2/(\beta N)$. Put

$$
D_N=\sqrt{\frac{N}{N+2/\beta-1}}\,G_N.
$$

There are constants $0<s_0<1$ and $K>0$ such that for every $N$ and $0<s<s_0$
there is a seed $X_N(s)$ independent of $G_N$ for which

$$
M_N(s)=\sqrt{1-s}\,X_N(s)+\sqrt{s}\,D_N
$$

matches $H_N$ as follows. For each upper-triangular position let $z=\sqrt N h_{ij}$ and
$w=\sqrt N M_N(s)_{ij}$. For nonnegative integers $a,b$ define
$m_{a,b}(u)=\mathbb E[(\operatorname{Re}u)^a(\operatorname{Im}u)^b]$. Then

$$
m_{a,b}(w)=m_{a,b}(z)\quad(1\le a+b\le 3),\qquad
|m_{a,b}(w)-m_{a,b}(z)|\le Ks\quad(a+b=4).
$$

Both $X_N(s)$ and $M_N(s)$ satisfy the same family conditions as $H_N$, allowing new
constants uniform in $N,s,i,j$. At complex positions one can preserve independent
components where required, or scalar covariance where required, including rotational
invariance if imposed in the latter case.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](gaussian-divisible-matrix-and-ou-flow.md)
- [Expected value of a random variable](../../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Variance of a real random variable](../../../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [Covariance as an integral of centred real variables](../../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)
- [Independent random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Bernoulli rescaling for a real entry with Gaussian noise](bernoulli-rescaling-for-a-real-entry-with-gaussian-noise.md)
- [One Bernoulli variable for a pair with scalar covariance](one-bernoulli-variable-for-a-pair-with-scalar-covariance.md)
- [Subtracting a row-normalized Gaussian variance profile](subtracting-a-row-normalized-gaussian-variance-profile.md)
- [Independent random variables with prescribed laws](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/exists-has-law-indep-fun.md)
- [I Indep bi Sup of pairwise disjoint](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Independent tuples on disjoint index sets](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Measurable functions of independent random variables are independent](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [The integral of a product of independent functions](../../../../foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Joint law of a finite independent family of random variables](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Scaling of the absolute moments of a centered Gaussian](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/integral-abs-rpow-gaussian-real.md)

## Expansion

Work with entries multiplied by $\sqrt N$. The coordinate variances have a common positive lower bound by comparability. In the rotation-invariant case use deterministic scaling, which also keeps independent coordinates independent. Otherwise, for independent real and imaginary parts use separate Bernoulli variables and factor mixed moments. For scalar covariance without independence, use one shared variable. Use the real construction on every diagonal.

Take the input copies, auxiliary variables and Gaussian coordinates independently across upper-triangular positions. Divide the resulting seeds by $\sqrt N$ and complete by symmetry or conjugation. The variance profile calculation gives the seed row sums. Only the fixed $p$-moment bound of the statement is used, not bounds at all orders.

## Sources

The matching result with the row-normalized Gaussian component is derived here.

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Definition 2.1 and (2.1) (not read; unverified). The reference is for the matrix conventions only.
