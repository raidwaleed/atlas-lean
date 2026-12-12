# Vapnik's leave-one-out support-vector bound

For the hard-margin SVM without offset, the leave-one-out error is at most the fraction of support vectors, which bounds the expected test error by the expected number of support vectors over the sample size.

**Theorem (Vapnik's leave-one-out bound).** Let $n\ge1$, let the data $(X_1,Y_1),\dots,(X_{n+1},Y_{n+1})$ be i.i.d. on $\mathbb R^p\times\{-1,1\}$ (or in a feature space via a kernel, with its norm) and almost surely separable by a hyperplane through the origin, and let $h_m$ denote the homogeneous hard-margin SVM, without offset, trained on $m$ points. Then the leave-one-out error of $h$ on the $n+1$ points is at most $\#SV_{n+1}/(n+1)$, where $\#SV_{n+1}$ is the number of support vectors of $h_{n+1}$; consequently

$$
\mathbb E\,\operatorname{err}(h_n)\le\frac{\mathbb E\,\#SV_{n+1}}{n+1}.
$$

Moreover, if $\|X_i\|\le R$ almost surely and $\rho_{n+1}$ is the margin of $h_{n+1}$, then

$$
\mathbb E\,\operatorname{err}(h_n)\le\frac{\mathbb E\,\min\big(\#SV_{n+1},\,R^2/\rho_{n+1}^2\big)}{n+1}.
$$

**With an offset.** The bound by the number of support vectors alone also holds for the hard-margin SVM with a free offset, if the data are almost surely separable by an affine hyperplane; when all training labels agree, let the classifier predict that label. The bound by $R^2/\rho_{n+1}^2$ does not carry over: for two opposite unit vectors with opposite labels both leave-one-out predictions are wrong, but $R^2/\rho_2^2=1$.

## Expansion

Show that removing a non-support vector leaves the hard-margin solution unchanged, so it is classified correctly when left out; hence leave-one-out errors occur only at support vectors. Prove that the leave-one-out estimate is an unbiased estimate of the expected risk of the classifier trained on $n$ points (Luntz–Brailovsky). For the margin version, show that a point misclassified when left out has a dual coefficient of at least $1/R^2$, while the dual coefficients sum to $1/\rho^2$; this gives both bounds together. This argument is for the SVM without offset. For the first bound with an offset, use that the dual coefficients of the two labels have equal sums. If both labels occur, then some coefficients of each label are positive, and these points fix the offset; so a point with coefficient zero can be removed without changing the solution. A point that is the only one with its label has a positive coefficient, so it is a support vector.

## Depends on

- [Hard-margin SVM and margin-based sample complexity](../../supervised-learning/logistic-regression-and-support-vector-machines/hard-margin-svm-and-margin-based-sample-complexity.md)

## Proof depends on

- [Hard-margin SVM and margin-based sample complexity](../../supervised-learning/logistic-regression-and-support-vector-machines/hard-margin-svm-and-margin-based-sample-complexity.md)

## Sources

- V. N. Vapnik, *Statistical Learning Theory*, Wiley (1998), Chapter 10 (support vector machines and leave-one-out bounds). [https://www.wiley.com/en-us/Statistical+Learning+Theory-p-9780471030034](https://www.wiley.com/en-us/Statistical+Learning+Theory-p-9780471030034)
- V. Vapnik and O. Chapelle, *Bounds on error expectation for support vector machines*, Neural Computation 12(9) (2000), main theorems. <https://doi.org/10.1162/089976600300015042>
