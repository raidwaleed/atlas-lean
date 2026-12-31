# Sum of squares about the mean of one group

Let $n,T\ge0$ be integers and let $y_{it}$, for $1\le i\le n$ and $1\le t\le T$, be real numbers: $T$ observations in each of $n$ groups. For $T\ge1$ let $\bar y_i=T^{-1}\sum_{t=1}^T y_{it}$ be the [mean of group $i$](../../../../linear-models-multivariate/cochran-s-theorem/group-mean.md). The sum of squares of group $i$ about its mean is

$$
Q_i=\begin{cases}\displaystyle\sum_{t=1}^T(y_{it}-\bar y_i)^2&\text{if }T\ge1,\\0&\text{if }T=0.\end{cases}
$$

See [Within-group sum of squares](../../../../linear-models-multivariate/cochran-s-theorem/analysis-of-variance/sum-sq-within.md) for the sum over all the groups, and [Gaussian groups with incidental means](gaussian-group-model.md) for the Neyman–Scott model of such observations.
