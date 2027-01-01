# Proportionality coefficient as scaled log-ratio variance

Let $A$ and $B$ be real random variables on a probability space, both square-integrable, with $\operatorname{var}(A) + \operatorname{var}(B) > 0$, and let

$$\rho(A, B) = \frac{\operatorname{var}(A + B) - \operatorname{var}(A - B)}{\operatorname{var}(A + B) + \operatorname{var}(A - B)}$$

be their [proportionality coefficient](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality.md). Then

$$\rho(A, B) = 1 - \frac{\operatorname{var}(A - B)}{\operatorname{var}(A) + \operatorname{var}(B)}.$$

## Proof sketch

Put $(A_i,A_j)=(A,B)$, write $v_k=\operatorname{var}(A_k)$ for $k=i,j$, and set $S = A_i + A_j$ and $D = A_i - A_j$. The covariance formula uses $\operatorname{var}(D) = v_i + v_j - 2\operatorname{cov}(A_i, A_j)$. For $v_iv_j>0$, the Pearson formula with correlation $r$ follows from $\operatorname{cov}(A_i, A_j) = r\sqrt{v_i v_j}$ after dividing numerator and denominator by $\sqrt{v_i v_j}$, so $\rho$ is $r$ shrunk by the ratio of the geometric to the arithmetic mean of the two variances. The displayed identity uses $\operatorname{var}(S) + \operatorname{var}(D) = 2(v_i + v_j)$, so $1 - \rho = \operatorname{var}(D)/(v_i + v_j) = 2\operatorname{var}(D)/(\operatorname{var}(S) + \operatorname{var}(D))$: the coefficient compares the within-pair variance $\operatorname{var}(D)$ with the group variance $\operatorname{var}(S)$, the squared lengths of the two diagonals of the parallelogram spanned by the centred variables in $L^2$. The sum-and-difference formula follows from $\operatorname{cov}(S, D) = v_i - v_j$, which gives the duality between the pair and its sum and difference.

## Remarks

The source's claims beyond the statement above, quoted from Erb and Notredame (2016):

- Introduction, on the log-ratio variances: they are near zero when genes $i$ and $j$ stay roughly proportional, $x_i \simeq m x_j$ over the observations, with $m$ some real number.
- After Eq. (1): $\beta$ turns out to be the estimated slope, in absolute value, of the plot of $A_i$ against $A_j$, an estimate known as the standardized major axis estimate (Taskinen and Warton 2011).
- After Eq. (2): it specialises a coefficient that Lin (1989) put forward to assess how reproducible measurements are.

The source's other claims about the coefficient are stated on these pages:

- Eq. (2), p. 23, as the source's form of the coefficient: [Proportionality covariance formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-covariance-formula.md).
- Proposition 1 (ii), p. 24: [Proportionality pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-pearson-formula.md).
- Proposition 1 (iii), p. 24: [Proportionality variance ratio formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-variance-ratio-formula.md) and [Proportionality reciprocal formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-reciprocal-formula.md).
- Proposition 1 (iv), p. 24: [Proportionality add sub slope formula](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub-slope-formula.md), with [Proportionality add sub](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-add-sub.md).
- Eq. (1): [Variance sub div pearson formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-pearson-formula.md); and, after Proposition 1, p. 24, the equivalent expression for $\phi$: [Variance sub div proportionality formula](../../../../../Probability/moments/proportionality-of-log-amounts/variance-sub-div-proportionality-formula.md).
- p. 23: [Proportionality mem Icc](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-mem-icc.md) and [Proportionality log eq neg one iff](../../../../../Probability/moments/proportionality-of-log-amounts/proportionality-log-eq-neg-one-iff.md).

For log amounts $A,B$ with variances $v_i,v_j$ and $D=A-B$, scaling the log-ratio variance by $v_i + v_j$ is natural because $\operatorname{var}(D) \le 2(v_i + v_j)$, with equality for reciprocal pairs. The individual variances $v_i$ are not observable on relative data; they are replaced by log-ratio variances against a reference once the data are log-ratio transformed, which is what makes the choice of reference matter.

## Sources

- I. Erb, C. Notredame, "How should we measure proportionality on relative gene expression data?", Theory in Biosciences 135 (2016) 21–36, Eq. (2) and Proposition 1 (i), pp. 23–24, with the proof of Proposition 1 (i) in the Appendix, p. 32, <https://doi.org/10.1007/s12064-015-0220-8>, PMCID PMC4870310.
