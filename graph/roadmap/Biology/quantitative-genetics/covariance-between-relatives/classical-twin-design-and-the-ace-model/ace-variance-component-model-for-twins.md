# The ACE variance-component model for twin and sibling data

**Model.** For a pair of relatives, with indices $j = 1, 2$, let $\rho$ be the genetic correlation of the pair: $\rho = 1$ for monozygotic twins and $\rho = \tfrac12$ for dizygotic twins and full siblings. Let $A_1, A_2, C, E_1, E_2$ be standard normal random variables, with $A_j$ the additive genetic value of member $j$, $C$ the environment shared by the pair, and $E_j$ the nonshared environment of member $j$ (measurement error included), such that $\operatorname{Cov}(A_1, A_2) = \rho$; the pair $(A_1, A_2)$, the variable $C$ and the pair $(E_1, E_2)$ are mutually independent, and $E_1$ and $E_2$ are independent. For real $a$, $c$, $e$, the phenotype of member $j$, after regressing out measured covariates, is

$$y_j = a\,A_j + c\,C + e\,E_j .$$

The value $\rho = \tfrac12$ assumes random mating. The shared environment $C$ enters both members alike and acts alike on monozygotic and dizygotic pairs, which is the equal-environments assumption. The independence of the components excludes gene–environment correlation, and the additive form of the model excludes gene–environment interaction.

For individual $j$ in family $i$ write the standardized phenotype, after regressing out measured covariates, as

$$y_{ij} = a\,A_{ij} + c\,C_i + e\,E_{ij},$$

with $A_{ij}$ the additive genetic value, $C_i$ the environment shared by family members, $E_{ij}$ the nonshared environment (measurement error included), all three standard normal, mutually independent, and $C$ constant within a family.

## Depends on

None: the definition is self-contained.

## Proof depends on

None: a definition has no proof.

## Expansion

By independence,

$$\operatorname{Var} y_j = a^2 + c^2 + e^2, \qquad \operatorname{Cov}(y_1, y_2) = \rho\,a^2 + c^2 .$$

For a phenotype of variance one, $a^2 + c^2 + e^2 = 1$, the model gives the correlation $r_{MZ} = a^2 + c^2$ of monozygotic pairs and $r_{DZ} = \tfrac12 a^2 + c^2$ of dizygotic pairs, with narrow-sense heritability $h^2 = a^2$. Monozygotic co-twins share both alleles at every locus, so $\operatorname{Cor}(A_1, A_2) = 1$. At each locus, dizygotic co-twins and full siblings share $0$, $1$ or $2$ alleles identical by descent, with probabilities $\tfrac14$, $\tfrac12$ and $\tfrac14$. The mean is one allele of the two, and this mean, not the probability of sharing exactly one allele, gives the relatedness $\tfrac12$ and so the coefficient $1/2$ on $a^2$ (this value of $\rho$ is an assumption of the model, not derived here), the same additive coefficient of relatedness that gives the parent–offspring and sibling covariances in Fisher's decomposition (see [Full-sib covariance in terms of variance components](../../fisher-s-decomposition-of-genetic-variance/cov-full-sibs-eq.md)). Both twin types share $C$ exactly, by the equal-environments assumption. Apart from $C$, their phenotypes are correlated only through the additive genetic values, with $\operatorname{Cov}(A_1, A_2) = \rho$. Subtracting the two correlations removes $c^2$ and leaves $a^2/2$, which is the Falconer doubling $a^2 = 2(r_{MZ} - r_{DZ})$ (see [Falconer's estimator](../falconer.md)); substituting back gives $c^2 = 2 r_{DZ} - r_{MZ}$, and the residual is $e^2 = 1 - r_{MZ}$, so the two correlations determine $a^2$, $c^2$ and $e^2$. The parameters are admissible only when $r_{MZ}/2 \le r_{DZ} \le r_{MZ}$; $r_{DZ} < r_{MZ}/2$ returns $c^2 < 0$ and signals dominance or epistasis rather than shared environment, while $r_{DZ} > r_{MZ}$ returns $a^2 < 0$. In the AE submodel $c = 0$ the heritability is $h^2 = r_{MZ}$. If measurement error is uncorrelated with the true components, then, because $E$ absorbs it, $e^2$ is an upper bound on the true nonshared-environmental variance, and $a^2$ and $c^2$ are correspondingly attenuated when the phenotype is noisy; conversely, dominance variance, which contributes $1$ to monozygotic and $1/4$ to dizygotic correlations, is confounded with $a^2$ and $c^2$ and inflates the estimated heritability when ignored. As an illustration, a hair-cortisol phenotype with $r_{MZ} = 0.66$ and $r_{DZ} = 0.42$ lies above the $r_{MZ}/2$ boundary; the AE submodel was not rejected and gave a heritability near $0.7$.

**Estimation and model choice.** Rather than solving the moment equations, fit the parameters by maximizing the multivariate normal likelihood of all observed family vectors (see [Log-density of the multivariate Gaussian](../../../../Probability/linear-models-multivariate/gaussian-maximum-likelihood/log-multivariate-gaussian-pdfreal.md)), which uses incomplete pairs and unpaired individuals for the means and variances and handles covariates in the mean structure. Joint normality of the family vectors is an additional assumption of this fit, or else the likelihood is only a working one: the model fixes the normal distribution of $A_1$ and of $A_2$ and their covariance, which does not make them jointly normal. Nested submodels (AE, with $c = 0$; CE, with $a = 0$) are compared with the full model by the likelihood-ratio statistic $2(\log L_{\text{full}} - \log L_{\text{sub}})$. Rietschel et al. (2017, Methods) report likelihood-ratio chi-square tests, which refer this statistic to a $\chi^2$ distribution whose degrees of freedom equal the number of constrained parameters. This is the source's practice, not a general law for constraints on the boundary, such as $a^2 = 0$ or $c^2 = 0$. The most parsimonious model not rejected is reported. Failing to reject $c = 0$ is weak evidence: twin samples of a few hundred pairs have little power to separate $a^2$ from $c^2$, because both enter only through two correlations.

## Remarks

**The source's claims beyond the statement above.** Rietschel et al. (2017), Methods, "Twin correlations, heritability of HCC, and shared covariance with psychological variables": the model is fitted by full maximum likelihood with the program Mx, and incomplete pairs and single twins are included, so that they too inform the means and variances; AE and CE are each compared with ACE by likelihood-ratio chi-square tests, to find the simplest adequate variance structure; and sex, age, age squared and interactions are covariates throughout.

## Sources

- L. Rietschel, F. Streit, G. Zhu, K. McAloney, J. Frank, B. Couvy-Duchesne, S. H. Witt, T. M. Binz, et al., *Hair cortisol in twins: heritability and genetic overlap with psychological variables and stress-system genes*, Scientific Reports 7 (2017), 15351, <https://doi.org/10.1038/s41598-017-11852-3>, PMCID PMC5703444. Methods, "Twin correlations, heritability of HCC, and shared covariance with psychological variables" (structural equation models partitioning variance into additive genetic, shared environmental and unique environmental components, full maximum likelihood using unpaired twins and singletons, AE and CE submodels compared with ACE by likelihood-ratio chi-square tests, covariates in the mean) and Results, "Heritability" (the monozygotic and dizygotic correlations and the resulting heritability estimate). The variance and correlation formulas, the identification formulas and the admissibility cone are standard and derived here.
