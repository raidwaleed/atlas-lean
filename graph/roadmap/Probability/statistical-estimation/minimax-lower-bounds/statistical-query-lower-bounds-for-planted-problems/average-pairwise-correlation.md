# Average pairwise correlation of a finite family of distributions

Let $D$ be a probability measure on a measurable space $\mathcal{X}$, and let $\mathcal{H}'$ be a nonempty finite set, with $|\mathcal{H}'|$ members, of probability measures $D'$ on $\mathcal{X}$ that are absolutely continuous with respect to $D$ and whose densities $\tfrac{dD'}{dD}$ satisfy $\tfrac{dD'}{dD} - 1 \in L^2(D)$. The **average pairwise correlation** of $\mathcal{H}'$ relative to $D$ is

$$
\rho(\mathcal{H}', D) = \frac{1}{|\mathcal{H}'|^2} \sum_{D_1, D_2 \in \mathcal{H}'} |\chi_D(D_1, D_2)|,
$$

where $\chi_D(D_1, D_2)$ is the [pairwise correlation](pairwise-correlation-relative-to-a-reference-distribution.md) of $D_1$ and $D_2$ relative to $D$. The sum runs over all ordered pairs, the pairs with $D_1 = D_2$ included.

See [Statistical dimension with average correlation](vstat-oracle-statistical-dimension.md) for the statistical dimension.

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214.
