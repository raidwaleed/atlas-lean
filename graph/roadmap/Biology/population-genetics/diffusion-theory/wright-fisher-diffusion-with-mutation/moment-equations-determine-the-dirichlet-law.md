# The moment equations of the parent-independent Wright–Fisher generator determine the Dirichlet law

Let $K\ge2$, $\theta>0$ and $\nu$ a probability vector with all $\nu_i>0$, and let $L$ be the neutral [$K$-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md), $Lf=\frac12\sum_{i,j}x_i(\delta_{ij}-x_j)\partial_i\partial_jf+\frac\theta2\sum_i(\nu_i-x_i)\partial_if$ on the simplex $\Delta_K=\{x\in[0,1]^K:\sum_ix_i=1\}$. If $\mu$ is a Borel probability measure on $\Delta_K$ with

$$\int_{\Delta_K}L(x^n)\,d\mu=0\qquad\text{for every monomial }x^n=\textstyle\prod_ix_i^{n_i},\ n\in\mathbb Z_{\ge0}^K,$$

then $\mu$ is the Dirichlet law $\mathrm{Dirichlet}(\theta\nu_1,\dots,\theta\nu_K)$.

## Depends on

- [The K-allele generator with parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)

## Proof depends on

- [The Dirichlet law is stationary for parent-independent mutation](../wright-fisher-diffusion-with-selection-and-mutat/dirichlet-stationary-law-for-parent-independent.md), for the action of $L$ on monomials and for the moment equations of the Dirichlet law
- [Point-separating subalgebras are dense](../../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md), for the density of polynomials in the continuous functions on $\Delta_K$
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

## Sources

- S. N. Ethier and T. G. Kurtz, Fleming–Viot processes in population genetics, SIAM J. Control Optim. 31 (1993), 345–386, <https://doi.org/10.1137/0331019> (not read; unverified), for the uniqueness of the stationary law.

The statement in this form and its proof are derived here.
