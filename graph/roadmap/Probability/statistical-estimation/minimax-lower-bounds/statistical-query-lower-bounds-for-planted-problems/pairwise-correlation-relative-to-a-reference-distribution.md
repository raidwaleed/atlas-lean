# Pairwise correlation relative to a reference distribution

Let $D$ be a probability measure on a measurable space $\mathcal{X}$, and let $D_1$ and $D_2$ be probability measures on $\mathcal{X}$ that are absolutely continuous with respect to $D$ and whose densities $\tfrac{dD_i}{dD}$ satisfy $\tfrac{dD_i}{dD} - 1 \in L^2(D)$ for $i = 1, 2$. The **pairwise correlation** of $D_1$ and $D_2$ relative to $D$ is the finite number

$$
\chi_D(D_1, D_2) = \int \Bigl(\frac{dD_1}{dD} - 1\Bigr)\Bigl(\frac{dD_2}{dD} - 1\Bigr) \, dD.
$$

The measures $D_1$ and $D_2$ may be equal, and either of them may be $D$ itself.

See [Average pairwise correlation of a finite family of distributions](average-pairwise-correlation.md) for the average over a finite family.

## Remarks

The densities exist because $D_1$ and $D_2$ are absolutely continuous with respect to $D$. The point masses at two distinct points, for instance, have no density with respect to each other when some measurable set contains exactly one of the two points. This is not part of the definition.

## Sources

- V. Feldman, E. Grigorescu, L. Reyzin, S. Vempala, Y. Xiao, "Statistical Algorithms and a Lower Bound for Detecting Planted Cliques", Journal of the ACM 64 (2017), arXiv:1201.1214.
