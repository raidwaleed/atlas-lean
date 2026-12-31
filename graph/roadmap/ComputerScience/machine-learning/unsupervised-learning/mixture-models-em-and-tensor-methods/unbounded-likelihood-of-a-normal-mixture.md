# Unbounded likelihood for a nonempty sample in a normal mixture with at least two components and free means and variances

Let $k \ge 2$ and $n \ge 1$ be integers, let $x_1, \dots, x_n$ be real numbers, not necessarily distinct, and let $p_1, \dots, p_k > 0$ be weights with $p_1 + \cdots + p_k = 1$. For real means $\mu = (\mu_1, \dots, \mu_k)$ and standard deviations $\sigma = (\sigma_1, \dots, \sigma_k)$ with all $\sigma_j > 0$, the likelihood of the sample under the mixture of the normal distributions $N(\mu_j, \sigma_j^2)$ with weights $p_j$ is

$$L(\mu, \sigma) = \prod_{i=1}^{n} \sum_{j=1}^{k} \frac{p_j}{\sigma_j \sqrt{2\pi}} \exp\Bigl( -\frac{(x_i - \mu_j)^2}{2 \sigma_j^2} \Bigr).$$

Then

$$\sup_{\mu, \sigma} L(\mu, \sigma) = \infty .$$

So no choice of the means and variances maximizes the likelihood.

## Expansion

Put $\mu_1 = x_1$, keep the other means fixed, put $\sigma_j = 1$ for $j \ge 2$, and let $\sigma_1$ tend to $0$. The factor for $i = 1$ is at least $p_1 / (\sigma_1 \sqrt{2\pi})$, which tends to infinity. Every other factor is at least the term of its sum for $j = 2$, a positive number that does not depend on $\sigma_1$. So the product tends to infinity. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Day's article for the unbounded likelihood of a normal mixture with unequal variances, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. E. Day, "Estimating the components of a mixture of normal distributions", *Biometrika* 56 (1969), 463–474 (not read; unverified).
