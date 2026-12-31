# Dasgupta's polynomial-time learning of separated Gaussian mixtures

Mixtures of $k$ approximately spherical Gaussians whose means are separated by a constant multiple of $\sqrt d$ times the scale can be learned in polynomial time by random projection and clustering.

**Theorem (Dasgupta; Vempala–Wang).** Let $X$ be drawn from a mixture $\sum_{i=1}^kw_iN(\mu_i,\Sigma_i)$ in $\mathbb R^d$ with weights $w_i\ge w_{\min}>0$ and covariances of bounded eccentricity. Call the mixture $c$-separated if $\|\mu_i-\mu_j\|\ge c\sqrt{d\,\max(\lambda_{\max}(\Sigma_i),\lambda_{\max}(\Sigma_j))}$ for all $i\ne j$.

1. (Dasgupta) For $c>1/2$, an algorithm that randomly projects to $O(\log k)$ dimensions, clusters there and lifts back recovers all means with high probability, to any desired accuracy relative to the largest standard deviation of the components, in time polynomial in $d$, $k$, $1/w_{\min}$ and the inverse accuracy.
2. (Vempala–Wang) For mixtures of spherical Gaussians, projecting onto the span of the top $k$ principal components preserves inter-mean distances while shrinking the within-component spread for $d>k$ (the expected squared distance of a point from the mean of its component drops from $d\sigma_i^2$ to $k\sigma_i^2$, where $\sigma_i^2>0$ is the variance of the component in each direction; for $d\le k$ nothing changes), and a separation of order $(k\log(d/w_{\min}))^{1/4}$ times the largest standard deviation suffices for polynomial-time learning.

The time can be linear in $d$ if the error is measured on the scale $\sigma\sqrt d$ of the separation. Let the mixture be $c$-separated with a fixed $c>0$, and let all covariances be $\sigma^2I$ with the same $\sigma>0$. Then there are a constant $C_c$ and a number $N$ of samples, which is polynomial in $k$, $1/w_{\min}$ and $1/\varepsilon$ and does not depend on $d$, such that for $d\ge C_c\log N$ all means are recovered with high probability up to an error of $\varepsilon\sigma\sqrt d$ in time $O(N^2d)$. The Expansion gives the method, and it shows why the time is not linear for an error of $\varepsilon\sigma$.

## Expansion

Show that random projection to $O(\log k)$ dimensions approximately preserves pairwise mean distances (Johnson–Lindenstrauss) while making each projected component more spherical, so the $c\sqrt d$ separation becomes a constant separation in low dimension. Cluster the projected sample by single-linkage-type rules, map clusters back and estimate the means by averaging. The averages are accurate only if almost all points are assigned to their own component. If the components overlap, they are biased: for two components with equal weights, variance $1$ and means $\pm0.3$ in dimension one, which is allowed by $c>1/2$, splitting the sample at $0$ and averaging gives $\pm\mathbb E|N(0.3,1)|$ in the limit. So say for which dimensions and separations the assignments are correct, or how the bias is removed. Projecting one point costs $O(d\log k)$ operations, which is linear in $d$. The whole running time isn't linear in $d$ for an accuracy relative to the standard deviation: already for one component $N(\mu,\sigma^2I)$ an error of $\varepsilon\sigma$ in the mean needs a number of samples of order $d/\varepsilon^2$. For an error of $\varepsilon\sigma\sqrt d$ it can be linear. Let all covariances be $\sigma^2I$; we may take $c\le1$. For $d\ge C_c\log N$ with $C_c$ of order $c^{-4}$, with high probability all squared distances between two of the $N$ samples from the same component are $2\sigma^2d$ up to an error $O(\sigma^2\sqrt{d\log N})$, which is at most $\frac{c^2}8\sigma^2d$, and between different components they are at least $2\sigma^2d+\frac34c^2\sigma^2d$. So compute all distances in time $O(N^2d)$ and join two samples when their squared distance is at most $1+\frac{c^2}4$ times the smallest one, which belongs to two samples from the same component, because $N>k$. This gives exactly the components. The average of $N_i$ points of a component has an error of order $\sigma\sqrt{d/N_i}$, so it is enough that every $N_i$ is at least of order $1/\varepsilon^2$. For this $N$ of order $\frac1{w_{\min}}\big(\frac1{\varepsilon^2}+\log k\big)$ suffices at a fixed success probability. For the spectral version, show that the population second moment is a multiple of the identity plus the second moment of the means, also when the spherical variances differ, so that its top-$k$ principal subspace contains the means; the subspace computed from a sample only approximates it.

## Depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Proof depends on

- [Johnson–Lindenstrauss lemma](../../../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md)

## Sources

- S. Dasgupta, *Learning mixtures of Gaussians*, Proceedings of the 40th Annual Symposium on Foundations of Computer Science (1999), main theorem. <https://doi.org/10.1109/SFFCS.1999.814639>
- S. Vempala and G. Wang, *A spectral algorithm for learning mixture models*, Journal of Computer and System Sciences 68(4) (2004), main theorem. <https://doi.org/10.1016/S0022-0000(03)00180-6>
