# The Gaussian β-ensemble

For $\beta > 0$ and $N \ge 1$, the probability law $Q^N_\beta$ on $\mathbb{R}^N$ with density
$w_{\beta,N} / Z^N_\beta$ with respect to Lebesgue measure, where $w_{\beta,N}$ is the
[density](beta-ensemble-weight.md) and $Z^N_\beta = \int w_{\beta,N}$.

## Remarks

The source's claims beyond the statement above. For $\beta = 1, 2, 4$ the law $Q^N_\beta$ is the
joint law of the (unordered) eigenvalues of an $N \times N$ GOE, GUE or GSE matrix whose entries
have variance of order $1/N$, scaled as in the next paragraph, so that the spectrum fills $[-2, 2]$
in the limit $N \to \infty$. The change of variables to eigenvalues and eigenvectors produces the
Vandermonde factor $|\Delta(\lambda)|^\beta$, where
$\Delta(\lambda) = \prod_{i < j} (\lambda_j - \lambda_i)$, and the eigenvectors, chosen as in the
next paragraph, are Haar distributed and independent of the eigenvalues.

Let $A$ be a random real symmetric ($\beta = 1$), complex Hermitian ($\beta = 2$) or quaternionic
Hermitian ($\beta = 4$) $N \times N$ matrix whose density with respect to Lebesgue measure on the
real vector space of these matrices is proportional to
$\exp\bigl(-\frac{\beta N}{4} \operatorname{tr} A^2\bigr)$, where the trace is the sum of the $N$
diagonal entries. Put its eigenvalues in a uniformly random order that is independent of $A$. Then
they have the joint law $Q^N_\beta$. Almost surely the $N$ eigenvalues are distinct, so each unit
eigenvector is determined by the matrix up to a factor on the right: a sign ($\beta = 1$), a phase
($\beta = 2$) or a unit quaternion ($\beta = 4$). Choose the unit eigenvectors as a measurable
function of the matrix, and multiply them on the right by independent uniformly random factors of
this kind, independent also of the matrix and of the order of the eigenvalues. Then the matrix $U$
with these columns, in the order of the eigenvalues, is Haar distributed on the orthogonal, unitary
or compact symplectic group, and it is independent of the eigenvalues.

The previous paragraph is derived here and is not part of the definition. Since
$\operatorname{tr} A^2 = \sum_i \lambda_i^2$, the change of variables gives the eigenvalues a
density proportional to $w_{\beta,N}$. For a fixed element $g$ of the group, the map
$A \mapsto g A g^*$ is linear and preserves $\operatorname{tr} A^2$, so $g A g^*$ has the same law
as the matrix $A$ and the same eigenvalues. The chosen eigenvectors of $g A g^*$ and $g$ times those
of $A$ differ by factors on the right that depend on $A$ only. Multiplied by these, the random
factors are still uniform and independent of the matrix and of the order. So $gU$ is for $g A g^*$
what $U$ is for $A$, and, given the eigenvalues, $gU$ has the law of $U$ for every $g$. The Haar
probability measure is the only law with this property.

## Sources

- A. Guionnet, "Large deviations and stochastic calculus for large random matrices", *Probability
  Surveys* 1 (2004), 72–172, §3.1, formula (3.1.1) and the law $Q^N_\beta$.
